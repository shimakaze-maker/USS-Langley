"""Compare direct A072893 orbit iteration with the paper's classification."""

import argparse
from collections import Counter
from itertools import product
from math import gcd


SIX_CYCLE = (-3, -2, 1, 3, 2, -1)


def step(a, b):
    if (a - b) % 2 == 0:
        return b, (a + b) // 2
    return b, b - a


def orbit_cycle(a, b):
    """Return the cycle at its lexicographically least rotation."""
    positions = {}
    path = []
    while (a, b) not in positions:
        positions[a, b] = len(path)
        path.append(a)
        a, b = step(a, b)
    cycle = tuple(path[positions[a, b] :])
    return min(cycle[i:] + cycle[:i] for i in range(len(cycle)))


def predicted_cycle(a, b):
    """Apply the character formula for a primitive pair."""
    residue = (a + 2 * b) % 7
    if residue == 0:
        return SIX_CYCLE
    character = 1 if residue in (1, 2, 4) else -1
    if a % 2 == 0 and b % 2 == 1:
        character = -character
    return (-character,)


def verify(seeds, radius):
    seed_classes = Counter()
    accepted = []
    expected_residues = {0: -1, 1: 1, 2: 1, 3: 0, 4: -1, 5: -1, 6: 1}
    cycles = {1: (1,), -1: (-1,), 0: SIX_CYCLE}
    for x in range(1, seeds + 1):
        observed = orbit_cycle(1, x)
        outcome = expected_residues[x % 7]
        if observed != cycles[outcome]:
            raise AssertionError((x, observed, outcome))
        seed_classes[outcome] += 1
        if observed == (1,):
            accepted.append(x)

    expected_prefix = [7 * (i // 3) + (1, 2, 6)[i % 3] for i in range(len(accepted))]
    if accepted != expected_prefix:
        raise AssertionError("The enumeration does not match the closed form")

    primitive_pairs = 0
    coordinates = range(-radius, radius + 1)
    for a, b in product(coordinates, repeat=2):
        observed = orbit_cycle(a, b)
        if a == b:
            if observed != (a,):
                raise AssertionError((a, b, observed, (a,)))
            continue
        common = gcd(a, b)
        if common == 1:
            primitive_pairs += 1
            expected = {predicted_cycle(a, b)}
        else:
            odd_part = common // (common & -common)
            expected = {(odd_part,), (-odd_part,), tuple(odd_part * t for t in SIX_CYCLE)}
        if observed not in expected:
            raise AssertionError((a, b, observed, expected))

    print(f"Positive seeds checked: {seeds:,}")
    print(f"  fixed at 1: {seed_classes[1]:,}")
    print(f"  fixed at -1: {seed_classes[-1]:,}")
    print(f"  six-cycle: {seed_classes[0]:,}")
    print(f"First seeds reaching 1: {accepted[:15]}")
    print(f"Signed pairs checked: {len(coordinates) ** 2:,}")
    print(f"  off-diagonal primitive pairs: {primitive_pairs:,}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--seeds", type=int, default=100_000)
    parser.add_argument("--radius", type=int, default=120)
    args = parser.parse_args()
    if args.seeds < 0 or args.radius < 0:
        parser.error("both bounds must be nonnegative")
    verify(args.seeds, args.radius)
