"""Certify the maximum hypothesis by covering the sorted overlap simplex."""

import argparse
from contextlib import nullcontext
from functools import lru_cache
import gzip
from itertools import combinations
import json
from math import gcd, lcm
from pathlib import Path
from typing import NamedTuple

import numpy as np

from check_local_peak import inverse
from find_tangent import COLORS, EDGES, NEIGHBORS, PERMUTATIONS, SPECTRUM, optimize_tangent


SCALE = 10 ** 34
SERIES_SCALE = 10 ** 45
SERIES_TERMS = 48
VERTEX_PAIRS = tuple(combinations(range(5), 2))
CELL_PERMUTATIONS = tuple(tuple(index for index, p in enumerate(PERMUTATIONS) if p[i] == j)
                          for i, j in COLORS)
PARITY = tuple((-1) ** sum(p[i] > p[j] for i, j in combinations(range(3), 2))
               for p in PERMUTATIONS)
EVEN = tuple(i for i, sign in enumerate(PARITY) if sign > 0)
ODD = tuple(i for i, sign in enumerate(PARITY) if sign < 0)
EDGE_COORDINATES = tuple((list(NEIGHBORS[i]).index(j), list(NEIGHBORS[j]).index(i)) for i, j in EDGES)


def ceil_ratio(numerator, denominator):
    return -(-numerator // denominator)


def log_series(numerator, denominator):
    # This encloses log((1+z)/(1-z)) for 0 <= z <= 1/3.
    assert 0 <= 3 * numerator <= denominator
    if numerator == 0:
        return 0, 0
    power = numerator * SERIES_SCALE // denominator
    squared = power * power // SERIES_SCALE
    total = 0
    for term in range(SERIES_TERMS):
        total += power // (2 * term + 1)
        power = power * squared // SERIES_SCALE
    return 2 * total, 2 * total + 6 * SERIES_TERMS + 1


assert 18 * SERIES_SCALE < 8 * (2 * SERIES_TERMS + 1) * 3 ** (2 * SERIES_TERMS + 1)
LOG_TWO_LOWER, LOG_TWO_UPPER = log_series(1, 3)


@lru_cache(maxsize=100000)
def log_integer(argument):
    assert 0 < argument
    exponent = argument.bit_length() - 1
    power = 1 << exponent
    lower, upper = log_series(argument - power, argument + power)
    lower += exponent * LOG_TWO_LOWER
    upper += exponent * LOG_TWO_UPPER
    return lower * SCALE // SERIES_SCALE, ceil_ratio(upper * SCALE, SERIES_SCALE)


def dual_projection():
    # This map solves the least-squares normal equations for the edge costs.
    normal = [[4 if i == j else int(j in NEIGHBORS[i]) for j in range(9)] for i in range(9)]
    normal_inverse = inverse(normal)
    rational = [[row[i] + row[j] for i, j in EDGES] for row in normal_inverse]
    denominator = lcm(*(value.denominator for row in rational for value in row))
    return denominator, [[int(denominator * value) for value in row] for row in rational]


DUAL_DENOMINATOR, DUAL_MATRIX = dual_projection()
UNIFORM_LOWER = (2 * log_integer(900)[0] + 5 * log_integer(5)[0]
                 - 5 * log_integer(4)[1] - 3 * log_integer(9)[1])


def partition_logs(reference):
    binary_rationals = [float(value).as_integer_ratio() for value in reference]
    denominator = lcm(*(divisor for _, divisor in binary_rationals))
    integers = [numerator * (denominator // divisor) for numerator, divisor in binary_rationals]
    powers = [[argument ** exponent for exponent in range(6)] for argument in integers]
    partition = 0
    moments = [0] * 4
    for (a, b, c, d), coefficient in SPECTRUM.items():
        weight = coefficient * powers[0][a] * powers[1][b] * powers[2][c] * powers[3][d]
        partition += weight
        for i, exponent in enumerate((a, b, c, d)):
            moments[i] += exponent * weight
    slope_parts = [log_integer(moment)[1] - 2 * log_integer(argument)[0]
                   for moment, argument in zip(moments, integers)]
    return log_integer(partition)[0], slope_parts, tuple(integers)


class Plane(NamedTuple):
    coefficients: tuple[int, ...]
    references: tuple[tuple[int, ...], ...]
    dual: tuple[int, ...]


def certified_plane(reference):
    logs = [partition_logs(row) for row in reference]
    costs = [logs[i][1][a] + logs[j][1][b] for (i, j), (a, b) in zip(EDGES, EDGE_COORDINATES)]
    dual = [ceil_ratio(sum(coefficient * cost for coefficient, cost in zip(row, costs)), DUAL_DENOMINATOR)
            for row in DUAL_MATRIX]
    deficit = max(cost - dual[i] - dual[j] for cost, (i, j) in zip(costs, EDGES))
    correction = ceil_ratio(max(deficit, 0), 2)
    dual = [value + correction for value in dual]
    assert all(dual[i] + dual[j] >= cost for cost, (i, j) in zip(costs, EDGES))
    return Plane(tuple(5 * value - 3 * log_p for value, (log_p, _, _) in zip(dual, logs)),
                 tuple(integers for _, _, integers in logs), tuple(dual))


def near_uniform(overlaps, denominator):
    return all(10 ** 7 * abs(9 * value - denominator) <= 9 * denominator
               for vertex in overlaps for value in vertex)


def entropy_upper(vertex, denominator):
    result = 0
    for numerator in vertex:
        if numerator:
            factor = gcd(numerator, denominator)
            log_overlap = log_integer(numerator // factor)[1] - log_integer(denominator // factor)[0]
            result += 3 * numerator * log_overlap
    return result


def closed_by_plane(plane, overlaps, entropy, denominator):
    return all(sum(a * b for a, b in zip(plane.coefficients, vertex)) + correction < denominator * UNIFORM_LOWER
               for vertex, correction in zip(overlaps, entropy))


def simplex_root():
    subsets = (EVEN[1:], EVEN[-1:], ODD, ODD[1:], ODD[-1:])
    return tuple(tuple(6 // len(subset) if i in subset else 0 for i in range(6))
                 for subset in subsets)


def bisect(simplex, overlaps):
    first, second = max(VERTEX_PAIRS,
                        key=lambda pair: sum((a - b) ** 2 for a, b in zip(overlaps[pair[0]], overlaps[pair[1]])))
    doubled = [tuple(2 * value for value in vertex) for vertex in simplex]
    midpoint = tuple(a + b for a, b in zip(simplex[first], simplex[second]))
    lower, upper = doubled.copy(), doubled.copy()
    lower[first] = upper[second] = midpoint
    return (first, second), (tuple(lower), tuple(upper))


def reference_at_center(simplex, denominator):
    weights = np.array([sum(vertex[i] for vertex in simplex) / (5 * denominator) for i in range(6)])
    displacement = (min(weights[i] for i in ODD) - min(weights[i] for i in EVEN)) / 2
    weights += displacement * np.array(PARITY)
    _, reference = optimize_tangent(weights)
    return reference


def cover(max_nodes, certificate=None):
    stack = [(simplex_root(), 6, 0, None)]
    visited = by_tangent = by_local = subdivisions = max_depth = 0
    plane_ids = {}

    def emit(*values):
        if certificate is not None:
            print(json.dumps(values, separators=(",", ":")), file=certificate)

    def tangent_leaf(plane):
        if certificate is None:
            return
        if plane not in plane_ids:
            plane_ids[plane] = len(plane_ids)
            emit("plane", plane.references, plane.dual)
        emit("strict", plane_ids[plane])

    emit("qed-e060", 1)
    while stack:
        if visited == max_nodes:
            raise RuntimeError(f'node limit reached with {len(stack)} cells pending')
        simplex, weight_denominator, depth, plane = stack.pop()
        visited += 1
        max_depth = max(depth, max_depth)
        overlaps = [tuple(sum(vertex[i] for i in covering) for covering in CELL_PERMUTATIONS)
                    for vertex in simplex]
        denominator = weight_denominator * 3
        if near_uniform(overlaps, denominator):
            emit("local")
            by_local += 1
            continue
        entropy = [entropy_upper(vertex, denominator) for vertex in overlaps]
        if plane is not None and closed_by_plane(plane, overlaps, entropy, denominator):
            tangent_leaf(plane)
            by_tangent += 1
            continue
        try:
            reference = reference_at_center(simplex, weight_denominator)
        except (ArithmeticError, np.linalg.LinAlgError, ValueError):
            pass
        else:
            plane = certified_plane(reference)
            if closed_by_plane(plane, overlaps, entropy, denominator):
                tangent_leaf(plane)
                by_tangent += 1
                continue
        if depth == 140:
            raise RuntimeError(f'unresolved simplex at depth {depth}: {overlaps}/{denominator}')
        split, children = bisect(simplex, overlaps)
        emit("split", *split)
        stack.extend((child, 2 * weight_denominator, depth + 1, plane) for child in children)
        subdivisions += 1
        if subdivisions % 1000 == 0:
            print(f'{visited} visited, {by_tangent} strict, {by_local} local, depth {max_depth}', flush=True)
    print(f'Certified {visited} cells, {by_tangent} strict leaves, {by_local} local leaves, depth {max_depth}')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--max-nodes', type=int, default=300000)
    parser.add_argument('--certificate', type=Path, help='Write a gzip JSON-lines proof tree')
    args = parser.parse_args()
    with (nullcontext() if args.certificate is None else gzip.open(args.certificate, 'xt', encoding='utf-8')) as certificate:
        cover(args.max_nodes, certificate)
