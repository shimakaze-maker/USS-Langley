#!/usr/bin/env python3
"""
Computational verification of John Tyler Rascoe's (k-1)-ary rooted tree
construction for sums of distinct powers of k (OEIS A000695, k > 2),
including verification of the Binary Block-Slot Master Invariant and
exact comparison with the literal leaf-only reading.
"""

from collections import defaultdict


def v2(x: int) -> int:
    """Return the 2-adic valuation of positive integer x."""
    c = 0
    while (x & 1) == 0:
        x >>= 1
        c += 1
    return c


def binary_blocks(n: int):
    """
    Write n = 2^{e_1} + ... + 2^{e_m} with e_1 > ... > e_m >= 0.
    Return list of (B_{j-1}, B_j - 1, e_j) representing disjoint depth intervals.
    """
    exponents = []
    bit = 0
    tmp = n
    while tmp > 0:
        if tmp & 1:
            exponents.append(bit)
        tmp >>= 1
        bit += 1
    exponents.reverse()
    blocks = []
    prefix = 0
    for e in exponents:
        size = 1 << e
        blocks.append((prefix, prefix + size - 1, e))
        prefix += size
    return blocks


def a_k(n: int, k: int) -> int:
    """Return the n-th sum of distinct powers of k (rebase n from base 2 to base k)."""
    res = 0
    p = 1
    while n > 0:
        if n & 1:
            res += p
        p *= k
        n >>= 1
    return res


def verify_intended_construction(k: int, max_n: int = 1024) -> None:
    """
    Simulate Rascoe's intended (k-1)-ary rooted tree construction up to max_n
    and verify all four clauses of the Master Invariant at every step n.
    """
    leaves = {0: 1}   # depth -> count of nodes with 0 children (k-1 spare slots)
    partial = {}      # depth -> count of nodes with 1 child   (k-2 spare slots)
    total = 1

    for n in range(1, max_n + 1):
        if n > 1:
            if n % 2 == 1:
                d = n - 2
                assert leaves.get(d, 0) >= 1, f"No leaf at depth {d} for k={k}, n={n}"
                leaves[d] -= 1
                if leaves[d] == 0:
                    del leaves[d]
                if k > 2:
                    partial[d] = partial.get(d, 0) + 1
                leaves[d + 1] = leaves.get(d + 1, 0) + 1
                total += 1
            else:
                r = v2(n)  # equals A001511(n/2)
                theta = n - (1 << r)  # equals n - 1 - A000225(r)
                new_leaves = defaultdict(int)
                new_partial = defaultdict(int)
                added = 0
                for d, cnt in leaves.items():
                    if d >= theta:
                        c = cnt * (k - 1)
                        new_leaves[d + 1] += c
                        added += c
                    else:
                        new_leaves[d] += cnt
                for d, cnt in partial.items():
                    if d >= theta:
                        c = cnt * (k - 2)
                        new_leaves[d + 1] += c
                        added += c
                    else:
                        new_partial[d] += cnt
                leaves = {d: c for d, c in new_leaves.items() if c > 0}
                partial = {d: c for d, c in new_partial.items() if c > 0}
                total += added

        # Clause 1: Depth support in [0, n - 1]
        all_depths = set(leaves.keys()) | set(partial.keys())
        assert all(0 <= d <= n - 1 for d in all_depths), f"Depth out of range at k={k}, n={n}"

        # Clause 2: Top-depth leaf count
        expected_top_leaves = 1 if (n % 2 == 1) else (k - 1)
        assert leaves.get(n - 1, 0) == expected_top_leaves, (
            f"Top leaf count mismatch at k={k}, n={n}: got {leaves.get(n - 1, 0)}, expected {expected_top_leaves}"
        )
        assert partial.get(n - 1, 0) == 0, f"Unexpected partial node at top depth n-1={n-1}"

        # Clause 3: Exact block slot totals
        blocks = binary_blocks(n)
        for idx, (lo, hi, e) in enumerate(blocks):
            block_slots = sum(
                leaves.get(d, 0) * (k - 1) + partial.get(d, 0) * (k - 2)
                for d in range(lo, hi + 1)
            )
            expected_slots = (k - 2) * (k ** e) + (1 if idx == len(blocks) - 1 else 0)
            assert block_slots == expected_slots, (
                f"Block slot mismatch at k={k}, n={n}, block=[{lo},{hi}]: "
                f"got {block_slots}, expected {expected_slots}"
            )

        # Clause 4: Exact node count
        assert total == a_k(n, k), f"Total mismatch at k={k}, n={n}: got {total}, expected {a_k(n, k)}"


def verify_literal_leaf_only_counterexample(k: int) -> int:
    """
    Simulate the literal leaf-only reading up to n=4 and verify N_lit(4) = k^2 - k + 2.
    """
    leaves = {0: 1}
    total = 1
    for n in range(2, 5):
        if n % 2 == 1:
            d = n - 2
            leaves[d] -= 1
            leaves[d + 1] = leaves.get(d + 1, 0) + 1
            total += 1
        else:
            r = v2(n)
            theta = n - (1 << r)
            new_leaves = defaultdict(int)
            added = 0
            for d, cnt in leaves.items():
                if d >= theta:
                    c = cnt * (k - 1)
                    new_leaves[d + 1] += c
                    added += c
                else:
                    new_leaves[d] += cnt
            leaves = {d: c for d, c in new_leaves.items() if c > 0}
            total += added
    expected = k * k - k + 2
    assert total == expected, f"Literal n=4 mismatch for k={k}: {total} != {expected}"
    return total


if __name__ == "__main__":
    ks = [2, 3, 4, 5, 6, 7, 8, 10]
    max_n = 1024
    for k in ks:
        verify_intended_construction(k, max_n=max_n)
        lit4 = verify_literal_leaf_only_counterexample(k)
        print(f"[PASS] k={k:2d}: Intended construction & all 4 invariant clauses verified for n=1..{max_n}; "
              f"literal n=4 gives {lit4} vs a_k(4)={k*k}")
