"""Check the recurrence against direct enumeration of restricted permutations."""

from collections import Counter


def count_by_winding(n: int) -> tuple[int, int, int, int]:
    """Enumerate injective assignments and tally their total displacements."""
    counts: Counter[int] = Counter()

    def visit(row: int, used: set[int], displacement_sum: int) -> None:
        if row == n:
            winding, remainder = divmod(displacement_sum, n)
            if remainder:
                raise ArithmeticError("A permutation must have integral winding.")
            counts[winding] += 1
            return

        for displacement in range(4):
            column = (row + displacement) % n
            if column in used:
                continue
            used.add(column)
            visit(row + 1, used, displacement_sum + displacement)
            used.remove(column)

    visit(0, set(), 0)
    return counts[0], counts[1], counts[2], counts[3]


def main() -> None:
    # OEIS A000382 b-file values at indices 4 through 12.
    oeis_terms = (6, 11, 20, 36, 65, 119, 218, 400, 735)
    tribonacci_lucas = [3, 1, 3]
    for _ in range(3, 4 + len(oeis_terms)):
        tribonacci_lucas.append(sum(tribonacci_lucas[-3:]))

    print(" n   w=0   w=1   w=2   w=3  count  count/4  OEIS A000382")
    normalized_counts = []
    for n, oeis_value in enumerate(oeis_terms, start=4):
        counts = count_by_winding(n)
        middle = tribonacci_lucas[n]
        if counts != (1, middle, middle, 1):
            raise ValueError(f"The winding formula failed at {n}.")
        total = sum(counts)
        normalized, remainder = divmod(total, 4)
        if remainder:
            raise ValueError(f"The count is not divisible by four at {n}.")
        if n >= 7 and normalized != sum(normalized_counts[-3:]) - 1:
            raise ValueError(f"The corrected recurrence failed at {n}.")
        normalized_counts.append(normalized)
        winding_columns = "  ".join(f"{count:4}" for count in counts)
        print(f"{n:2}  {winding_columns}  {total:5}  {normalized:7}  {oeis_value:12}")

    for n in (7, 8):
        index = n - 4
        actual = normalized_counts[index]
        conjectured = sum(normalized_counts[index - 3:index]) - 2
        if actual == conjectured:
            raise ValueError(f"The stated counterexample failed at {n}.")
        print(f"n={n}: count/4={actual}, conjectured recurrence={conjectured}")


if __name__ == "__main__":
    main()
