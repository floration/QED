"""Numerically find good reference points for the rigorous tangent inequality."""

from itertools import permutations

import numpy as np

from check_concavity import spectrum_polynomial


COLORS = tuple((first, second) for first in range(3) for second in range(3))
NEIGHBORS = np.array([
    [j for j, (c, d) in enumerate(COLORS) if a != c and b != d]
    for a, b in COLORS
])
EDGES = tuple((i, j) for i in range(9) for j in NEIGHBORS[i] if i < j)
EDGE_INDEX = {edge: idx for idx, edge in enumerate(EDGES)}
ROW_EDGES = np.array([
    [EDGE_INDEX[min(i, j), max(i, j)] for j in NEIGHBORS[i]]
    for i in range(9)
])
INCIDENCE = np.zeros((9, len(EDGES)))
INCIDENCE[np.repeat(np.arange(9), 4), ROW_EDGES.flat] = 1
BASIS = np.linalg.svd(INCIDENCE, full_matrices=True)[2][9:].T
ROW_BASIS = BASIS[ROW_EDGES]
SPECTRUM = spectrum_polynomial()
STATES = np.array(list(SPECTRUM), dtype=float)[:, :3]
LOG_WEIGHTS = np.log(list(SPECTRUM.values()))
PERMUTATIONS = tuple(permutations(range(3)))
PERMUTATION_VERTICES = np.array([
    [float(permutation[i] == j) / 3 for i, j in COLORS]
    for permutation in PERMUTATIONS
])
PERMUTATION_EDGES = np.array([
    [float(vertex[i] > 0 and vertex[j] > 0) * (5 / 6) for i, j in EDGES]
    for vertex in PERMUTATION_VERTICES
])


def log_partition(log_x, target):
    values = LOG_WEIGHTS + log_x @ STATES.T
    offsets = values.max(axis=1)
    weights = np.exp(values - offsets[:, None])
    normalizers = weights.sum(axis=1)
    log_phi = offsets + np.log(normalizers)
    return log_phi - (log_x * target).sum(axis=1), weights / normalizers[:, None]


def mean_parameters(target, start, tolerance=2e-11):
    log_x = start.copy()
    for _ in range(60):
        value, probabilities = log_partition(log_x, target)
        means = probabilities @ STATES
        deviations = STATES[None, :, :] - means[:, None, :]
        covariance = np.einsum('vp,vpi,vpj->vij', probabilities, deviations, deviations)
        gradient = means - target
        if np.max(np.abs(gradient)) < tolerance:
            return log_x, value, covariance

        step = np.linalg.solve(covariance, gradient[:, :, None])[:, :, 0]
        descent = (gradient * step).sum(axis=1)
        scale = np.ones(9)
        for _ in range(35):
            candidate = log_x - scale[:, None] * step
            candidate_value = log_partition(candidate, target)[0]
            accepted = candidate_value <= value - 1e-4 * scale * descent + 2e-14
            if np.all(accepted):
                log_x = candidate
                break
            scale[~accepted] /= 2
        else:
            raise ArithmeticError('mean optimization failed to find a descent step')
    raise ArithmeticError('mean optimization did not converge')


def evaluate_overlap(edges, overlap, log_x, mean_tolerance):
    rows = edges[ROW_EDGES]
    means = rows / overlap[:, None]
    if np.min(means) <= 0:
        return None
    row_sums = means[:, 0] + means[:, 1]
    column_sums = means[:, 0] + means[:, 2]
    if np.min(row_sums) <= 1 or np.max(row_sums) >= 4:
        return None
    if np.min(column_sums) <= 1 or np.max(column_sums) >= 4:
        return None
    log_x, conjugate, covariance = mean_parameters(means[:, :3], log_x, mean_tolerance)
    value = 0.5 * (rows * np.log(rows)).sum() + overlap @ (conjugate - np.log(overlap))
    return value, log_x, covariance


def optimize_tangent(weights):
    weights = np.array(weights, dtype=float)
    overlap = weights @ PERMUTATION_VERTICES
    edges = weights @ PERMUTATION_EDGES
    near_uniform = np.max(np.abs(overlap - 1 / 9)) < 0.0001
    mean_tolerance = 5e-15 if near_uniform else 2e-11
    edge_tolerance = 2e-14 if near_uniform else 5e-10
    log_x = np.zeros((9, 3))
    value, log_x, covariance = evaluate_overlap(edges, overlap, log_x, mean_tolerance)
    for _ in range(50):
        rows = edges[ROW_EDGES]
        padded_log_x = np.column_stack((log_x, np.zeros(9)))
        gradient = np.einsum('vei,ve->i', ROW_BASIS, 0.5 * (1 + np.log(rows)) - padded_log_x)
        if np.max(np.abs(gradient)) < edge_tolerance:
            return value, np.exp(padded_log_x)

        entropy_hessian = np.einsum('vei,ve,vej->ij', ROW_BASIS, 0.5 / rows, ROW_BASIS)
        transformed = np.linalg.solve(covariance, ROW_BASIS[:, :3, :])
        conjugate_hessian = np.einsum('vei,vej,v->ij', ROW_BASIS[:, :3, :], transformed, 1 / overlap)
        step = np.linalg.solve(conjugate_hessian - entropy_hessian, gradient)
        direction = BASIS @ step
        increase = gradient @ step
        scale = 1.0
        for _ in range(35):
            candidate_edges = edges + scale * direction
            try:
                candidate = evaluate_overlap(candidate_edges, overlap, log_x, mean_tolerance)
            except (ArithmeticError, np.linalg.LinAlgError):
                candidate = None
            if candidate is not None and candidate[0] >= value + 1e-4 * scale * increase - 2e-14:
                edges = candidate_edges
                value, log_x, covariance = candidate
                break
            scale /= 2
        else:
            raise ArithmeticError('edge optimization failed to find an ascent step')
    raise ArithmeticError('edge optimization did not converge')


def tangent_plane(reference):
    log_x = np.log(reference)
    log_phi, probability = log_partition(log_x[:, :3], np.zeros((9, 3)))
    means = probability @ STATES
    means = np.column_stack((means, 5 - means.sum(axis=1)))
    costs = np.zeros(len(EDGES))
    np.add.at(costs, ROW_EDGES, 0.5 * np.log(means) - log_x)
    dual = np.linalg.lstsq(INCIDENCE.T, costs, rcond=None)[0]
    dual += 0.5 * max(0, (costs - INCIDENCE.T @ dual).max())
    return log_phi + 5 * dual


def main():
    center = np.full(6, 1 / 6)
    value, reference = optimize_tangent(center)
    plane = tangent_plane(reference)
    center_overlap = center @ PERMUTATION_VERTICES
    bound = center_overlap @ (plane + 1.5 * np.log(center_overlap))
    print(f'At uniform overlap: log F = {value:.12f}, tangent bound = {bound:.12f}')


if __name__ == '__main__':
    main()
