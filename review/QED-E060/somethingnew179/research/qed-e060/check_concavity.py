"""Verify the polynomial certificate for local entropy concavity."""

from collections import defaultdict
from itertools import permutations
from math import factorial, prod


def spectrum_polynomial():
    polynomial = {}
    for first in range(6):
        for second in range(6 - first):
            for third in range(6 - first - second):
                fourth = 5 - first - second - third
                if min(first + second, third + fourth, first + third, second + fourth) > 0:
                    spectrum = (first, second, third, fourth)
                    polynomial[spectrum] = factorial(5) // prod(map(factorial, spectrum))
    return polynomial


def multiply(left, right):
    result = defaultdict(int)
    for a, first in left.items():
        for b, second in right.items():
            exponent = tuple(i + j for i, j in zip(a, b))
            result[exponent] += first * second
    return {exponent: value for exponent, value in result.items() if value}


def add_multiple(result, polynomial, multiplier):
    for exponent, value in polynomial.items():
        result[exponent] += multiplier * value


def covariance_difference(partition):
    first_moments = [
        {spectrum: weight * spectrum[i] for spectrum, weight in partition.items() if spectrum[i]}
        for i in range(3)
    ]
    matrix = {}
    for i in range(3):
        for j in range(3):
            second_moment = {
                spectrum: weight * spectrum[i] * spectrum[j]
                for spectrum, weight in partition.items()
                if spectrum[i] and spectrum[j]
            }
            entry = defaultdict(int)
            if i == j:
                add_multiple(entry, multiply(partition, first_moments[i]), 10)
            add_multiple(entry, multiply(partition, second_moment), -5)
            add_multiple(entry, multiply(first_moments[i], first_moments[j]), 3)
            matrix[i, j] = {exponent: value for exponent, value in entry.items() if value}
    return matrix


def determinant(matrix, size):
    result = defaultdict(int)
    for perm in permutations(range(size)):
        inversions = sum(perm[i] > perm[j] for i in range(size) for j in range(i + 1, size))
        term = {(0, 0, 0, 0): 1}
        for i, j in enumerate(perm):
            term = multiply(term, matrix[i, j])
        add_multiple(result, term, (-1) ** inversions)
    return result


def main():
    partition = spectrum_polynomial()
    assert len(partition) == 36
    matrix = covariance_difference(partition)
    for size, expected in enumerate((154, 949, 2766), start=1):
        coefficients = determinant(matrix, size).values()
        assert all(coefficient >= 0 for coefficient in coefficients)
        positive = sum(coefficient > 0 for coefficient in coefficients)
        assert positive == expected
        print(f"Minor {size}: {positive} positive coefficients and no negative coefficients")


if __name__ == "__main__":
    main()
