"""Exact checks for OEIS A271480 and two fixed boundary conditions (Python 3.9+)."""

from collections import defaultdict
from math import gcd


def append_letter(matrix, letter):
    """Right-multiply a polynomial matrix by one of two generic 2 by 2 matrices."""
    result = defaultdict(int)
    for (row, middle, powers), coefficient in matrix.items():
        for column in range(2):
            variable = 4 * letter + 2 * middle + column
            product = list(powers)
            product[variable] += 1
            result[row, column, tuple(product)] += coefficient
    return dict(result)


def polynomial_rank(rows):
    """Sparse Gaussian elimination over Q using primitive integer rows."""
    basis = {}
    for source in rows:
        row = source.copy()
        while row:
            pivot = min(row)
            if pivot not in basis:
                basis[pivot] = row
                break
            other = basis[pivot]
            common = gcd(row[pivot], other[pivot])
            left, right = other[pivot] // common, row[pivot] // common
            row = {key: left * value for key, value in row.items()}
            for key, value in other.items():
                row[key] = row.get(key, 0) - right * value
            divisor = gcd(*row.values())
            row = {key: value // divisor for key, value in row.items() if value}
    return len(basis)


def entry(matrix, i, j):
    return {powers: c for (r, s, powers), c in matrix.items() if (r, s) == (i, j)}


def dimension(n):
    return (2*n**4 + 8*n**3 + 4*n**2 + 88*n + 93 + 3*(-1)**n) // 96


def weight_dimension(i, j):
    return 1 + sum((i-k)*(j-k) for k in range(min(i, j)))


def central_dimension(i, j):
    """Count central basis elements in bidegree (i,j) from the Hilbert series."""
    if (i, j) == (0, 0):
        return 1
    # Remove K^2 of bidegree (2,2), then choose powers of w, u and v.
    # The remaining bidegree fixes the powers of the two linear invariants.
    return sum(((i-2-k)//2 + 1) * ((j-2-k)//2 + 1)
               for k in range(min(i, j) - 1))


def main():
    powers = (0,) * 8
    identity = {(0, 0, powers): 1, (1, 1, powers): 1}
    by_weight = {0: [identity]}
    print("n    variable B    B = E11    B = E12")
    for n in range(9):
        totals = [0, 0, 0]
        for j, matrices in sorted(by_weight.items()):
            ranks = (polynomial_rank(matrices),
                     polynomial_rank(entry(m, 0, 0) for m in matrices),
                     polynomial_rank(entry(m, 1, 0) for m in matrices))
            d = weight_dimension(n-j, j)
            expected = (d, d, d - central_dimension(n-j, j))
            if ranks != expected:
                raise ArithmeticError(f"n={n}, weight={j}: {ranks} != {expected}")
            totals = [a + b for a, b in zip(totals, ranks)]
        print(f"{n}    {totals[0]:10}    {totals[1]:7}    {totals[2]:7}")
        if totals[0] != dimension(n):
            raise ArithmeticError(f"Closed form failed at {n}")
        if n < 8:
            next_weights = defaultdict(list)
            for j, matrices in by_weight.items():
                for matrix in matrices:
                    for letter in (0, 1):
                        next_weights[j + letter].append(append_letter(matrix, letter))
            by_weight = next_weights

    for n in range(6, 101):
        value = (4*dimension(n-1) - 5*dimension(n-2) + 5*dimension(n-4)
                 - 4*dimension(n-5) + dimension(n-6))
        if dimension(n) != value:
            raise ArithmeticError(f"Recurrence failed at {n}")


if __name__ == "__main__":
    main()
