"""Certify the uniform Hessian bound using rational arithmetic."""

from fractions import Fraction as Q

from check_concavity import spectrum_polynomial


def reduce_rows(matrix, columns):
    matrix = [list(map(Q, row)) for row in matrix]
    pivots = []
    for column in range(columns):
        pivot = next((i for i in range(len(pivots), len(matrix)) if matrix[i][column]), None)
        if pivot is None:
            continue
        row = len(pivots)
        pivots.append(column)
        matrix[row], matrix[pivot] = matrix[pivot], matrix[row]
        scale = matrix[row][column]
        matrix[row] = [value / scale for value in matrix[row]]
        for i, current in enumerate(matrix):
            if i != row and current[column]:
                matrix[i] = [a - current[column] * b for a, b in zip(current, matrix[row])]
    return matrix, pivots


def inverse(matrix):
    size = len(matrix)
    augmented = [list(row) + [int(i == j) for j in range(size)] for i, row in enumerate(matrix)]
    reduced, pivots = reduce_rows(augmented, size)
    assert len(pivots) == size
    return [row[size:] for row in reduced]


def null_vectors(matrix):
    columns = len(matrix[0])
    reduced, pivots = reduce_rows(matrix, columns)
    basis = []
    for column in range(columns):
        if column in pivots:
            continue
        vector = [Q(0)] * columns
        vector[column] = Q(1)
        for row, pivot in enumerate(pivots):
            vector[pivot] = -reduced[row][column]
        basis.append(vector)
    return basis


def dot(left, right):
    return sum(a * b for a, b in zip(left, right))


def strictly_positive(matrix):
    for i in range(len(matrix)):
        pivot = matrix[i][i]
        assert pivot > 0
        for j in range(i + 1, len(matrix)):
            for k in range(i + 1, len(matrix)):
                matrix[j][k] -= matrix[j][i] * matrix[i][k] / pivot


def main():
    colors = [(i, j) for i in range(3) for j in range(3)]
    edges = [(i, j) for i, (a, b) in enumerate(colors) for j, (c, d) in enumerate(colors)
             if i < j and a != c and b != d]
    incident = [[index for index, edge in enumerate(edges) if i in edge] for i in range(9)]
    assert len(edges) == 18 and all(len(row) == 4 for row in incident)
    constraints = [
        [sum(int(colors[endpoint][axis] == c) for endpoint in edge) for edge in edges]
        for axis in (0, 1) for c in range(3)
    ]
    basis = null_vectors(constraints)
    assert len(basis) == 13

    partition = spectrum_polynomial()
    total = sum(partition.values())
    mean = Q(5, 4)
    covariance = [[sum(weight * (s[i] - mean) * (s[j] - mean) for s, weight in partition.items()) / total
                   for j in range(4)] for i in range(4)]
    # Every ordering of the incident edges used here agrees with the row and
    # column order of the four possible neighbor types.
    inverse_covariance = inverse([row[:3] for row in covariance[:3]])
    expected_modes = [(1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1)]
    for mode, eigenvalue in zip(expected_modes, (Q(11, 12), Q(11, 12), Q(229, 180))):
        assert [dot(row, mode) for row in covariance] == [eigenvalue * entry for entry in mode]

    def row_deviations(vector):
        degree_changes = [sum(vector[k] for k in row) / 5 for row in incident]
        deviations = [[vector[k] - mean * degree_changes[i] for k in row]
                      for i, row in enumerate(incident)]
        return degree_changes, deviations

    local = [row_deviations(vector) for vector in basis]

    def quadratic(i, j):
        degree_i, rows_i = local[i]
        degree_j, rows_j = local[j]
        penalty = sum(dot(left[:3], [dot(r, right[:3]) for r in inverse_covariance])
                      - Q(2, 5) * dot(left, right) for left, right in zip(rows_i, rows_j))
        return 9 * penalty - Q(27, 2) * dot(degree_i, degree_j) - Q(2, 5) * dot(basis[i], basis[j])

    strictly_positive([[quadratic(i, j) for j in range(len(basis))] for i in range(len(basis))])
    print('Uniform negative Hessian is strictly greater than 2/5 times the identity on the tangent space')


if __name__ == '__main__':
    main()
