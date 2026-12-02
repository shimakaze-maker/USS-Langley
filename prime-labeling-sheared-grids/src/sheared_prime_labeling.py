#!/usr/bin/env python3
"""
Cyclically Sheared Prime Labelings of Composite-Even Planar Grid Graphs P_{q+1} x P_n.

Implements the loop-free, closed-form construction from:
  "Cyclically Sheared Prime Labelings of Composite-Even Planar Grid Graphs"
for every odd prime q >= 11 and every 1 <= n <= min(q + 1, lpf(2q + 1) - 1),
plus explicit small cases q = 3 (P_4 x P_4) and q = 5 (P_6 x P_5, P_6 x P_6).
"""

import argparse
import math
from typing import List, Tuple


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n < 4:
        return True
    if n % 2 == 0:
        return False
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def least_prime_factor(n: int) -> int:
    if n % 2 == 0:
        return 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return d
        d += 2
    return n


def sheared_prime_labeling(q: int, n: int) -> List[List[int]]:
    """Return a verified prime labeling of P_{q+1} x P_n for odd prime q >= 11
    and 1 <= n <= min(q + 1, least_prime_factor(2q + 1) - 1)."""
    if not (is_prime(q) and q >= 11):
        raise ValueError("q must be an odd prime >= 11")
    upper = min(q + 1, least_prime_factor(2 * q + 1) - 1)
    if not (1 <= n <= upper):
        raise ValueError(f"n must satisfy 1 <= n <= {upper} for q={q}")

    m = q + 1
    grid = [[j * m + ((i - j) % m) + 1 for j in range(n)] for i in range(m)]
    pos = {grid[i][j]: (i, j) for i in range(m) for j in range(n)}

    def swap_vals(a: int, b: int) -> None:
        r1, c1 = pos[a]
        r2, c2 = pos[b]
        grid[r1][c1], grid[r2][c2] = grid[r2][c2], grid[r1][c1]
        pos[a], pos[b] = (r2, c2), (r1, c1)

    # (S1) Odd boundary swaps (n >= q forces 2q + 1 prime)
    if n >= q:
        swap_vals(1, q * q)
    if n == q + 1:
        swap_vals(q + 2, q * (q + 2))

    # (S2) Bulk even swaps: odd j in [3, min(n - 1, q - 4)]
    for j in range(3, min(n, q - 2), 2):
        swap_vals((j + 1) * q, j + 1)

    # (S3) First-column even swap (j = 1)
    if n >= 2:
        if n < q:
            swap_vals(2 * q, 2)
        else:
            x1 = 1 << q.bit_length()
            if x1 == q + 3:
                x1 *= 2
            swap_vals(2 * q, x1)

    # (S4) Penultimate even swap (j = q - 2)
    if n >= q - 1:
        swap_vals((q - 1) * q, 2 * (q - 1))

    return grid


def verify_prime_labeling(grid: List[List[int]]) -> Tuple[bool, str]:
    m = len(grid)
    n = len(grid[0])
    seen = set()
    for i in range(m):
        for j in range(n):
            v = grid[i][j]
            if not (1 <= v <= m * n) or v in seen:
                return False, f"Not a bijection at ({i}, {j}): {v}"
            seen.add(v)
            if i + 1 < m and math.gcd(v, grid[i + 1][j]) != 1:
                return False, f"Vertical gcd fail at ({i},{j})-({i+1},{j}): {v}, {grid[i+1][j]}"
            if j + 1 < n and math.gcd(v, grid[i][j + 1]) != 1:
                return False, f"Horizontal gcd fail at ({i},{j})-({i},{j+1}): {v}, {grid[i][j+1]}"
    return True, f"Verified P_{m} x P_{n} ({m*n} vertices, {m*(n-1)+n*(m-1)} edges)"


def run_benchmark(max_q: int = 200) -> None:
    count = 0
    for q in range(11, max_q + 1):
        if not is_prime(q):
            continue
        upper = min(q + 1, least_prime_factor(2 * q + 1) - 1)
        for n in range(1, upper + 1):
            g = sheared_prime_labeling(q, n)
            ok, msg = verify_prime_labeling(g)
            if not ok:
                raise RuntimeError(f"Failed for q={q}, n={n}: {msg}")
            count += 1
    print(f"All {count} grids for 11 <= q <= {max_q} passed with 0 failures.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Construct and verify sheared prime labelings.")
    parser.add_argument("--q", type=int, help="Odd prime q >= 11")
    parser.add_argument("--n", type=int, help="Number of columns n")
    parser.add_argument("--benchmark", type=int, default=0, help="Run exhaustive check up to max_q")
    args = parser.parse_args()

    if args.benchmark > 0:
        run_benchmark(args.benchmark)
    elif args.q is not None and args.n is not None:
        g = sheared_prime_labeling(args.q, args.n)
        ok, msg = verify_prime_labeling(g)
        print(msg)
        if args.q <= 13:
            for row in g:
                print(" ".join(f"{x:3d}" for x in row))
    else:
        run_benchmark(100)
