"""Exact counts for distinct-difference pairings, by missing mirror pairs."""
import argparse
from collections import Counter
from itertools import combinations, permutations


def folded_counts(n):
    """Enumerate unordered cycles with difference/sum labels (Theorem 1)."""
    counts = Counter()

    def cover(remaining, used, active, weight):
        if not remaining:
            counts[active] += weight
            return
        first, *rest = remaining
        mirror = 2 * first - 1
        if mirror not in used:
            cover(rest, used | {mirror}, active, weight)
        for size in range(3, len(remaining) + 1):
            for others in combinations(rest, size - 1):
                leftover = [v for v in rest if v not in others]
                for order in permutations(others):
                    if order[0] > order[-1]:
                        continue
                    cycle = (first,) + order
                    edges = list(zip(cycle, cycle[1:] + (first,)))

                    def decorate(pos, labels, odd_same):
                        if pos == size:
                            if not odd_same:
                                cover(leftover, labels, active + size, 2 * weight)
                            return
                        i, j = edges[pos]
                        for gap, same in ((abs(i - j), True), (i + j - 1, False)):
                            if gap not in labels:
                                decorate(pos + 1, labels | {gap}, odd_same ^ same)

                    decorate(0, used, False)

    cover(list(range(1, n + 1)), set(), 0, 1)
    return counts


def direct_counts(n):
    """Pair the least unused position with each feasible partner."""
    counts = Counter()

    def visit(free, gaps, mirrors):
        if not free:
            counts[n - mirrors] += 1
            return
        left_bit = free & -free
        left = left_bit.bit_length() - 1
        rest = free ^ left_bit
        choices = rest
        while choices:
            right_bit = choices & -choices
            choices ^= right_bit
            right = right_bit.bit_length() - 1
            gap = 1 << (right - left)
            if not gaps & gap:
                visit(rest ^ right_bit, gaps | gap, mirrors + (left + right == 2 * n - 1))

    visit((1 << (2 * n)) - 1, 0, 0)
    return counts


def subset_total(n):
    """Apply inclusion-exclusion to the vertex subsets of [2n]."""
    total = 0
    for subset in range(1 << (2 * n)):
        size = subset.bit_count()
        if size < 2 and n:
            continue
        coefficients = [1] + [0] * n
        for gap in range(1, 2 * n):
            choices = (subset & (subset >> gap)).bit_count()
            if choices:
                for degree in range(min(n, gap), 0, -1):
                    coefficients[degree] += choices * coefficients[degree - 1]
        total += (-1 if size % 2 else 1) * coefficients[n]
    return total


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--through', type=int, default=7)
    args = parser.parse_args()
    if args.through < 0:
        parser.error('--through must be nonnegative')
    # Published totals from OEIS A060963, starting at n=0.
    known = (1, 1, 1, 5, 29, 145, 957, 8397, 85169, 944221, 11639417)
    for n in range(args.through + 1):
        folded = folded_counts(n)
        direct = direct_counts(n)
        if folded != direct:
            raise ArithmeticError((n, folded, direct))
        total = sum(folded.values())
        if total != subset_total(n):
            raise ArithmeticError(f"subset formula disagrees at n={n}")
        if n < len(known) and total != known[n]:
            raise ArithmeticError((n, total, known[n]))
        print(f'n={n}  total={total}  by displaced pairs={dict(sorted(folded.items()))}', flush=True)


if __name__ == '__main__':
    main()
