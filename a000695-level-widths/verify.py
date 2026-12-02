#!/usr/bin/env python3
"""Reproduce the exact checks in Binary Rebasings from Rooted Tree Growth."""

import argparse
from collections import Counter
from math import comb


def rebase(index, base):
    result = 0
    for digit in format(index, "b"):
        result = base * result + int(digit)
    return result


def grow(base, limit, *, complete):
    """Yield depth profiles from an explicit tree, including the empty stage."""
    if base < 3 or limit < 0:
        raise ValueError("base must be at least 3 and limit must be nonnegative")
    yield ()
    if limit == 0:
        return

    capacity = base - 1
    # Each entry in a level is an index into the list of child lists.
    children = [[]]
    levels = [[0]]
    yield (1,)
    for stage in range(2, limit + 1):
        old_height = len(levels) - 1
        levels.append([])
        if stage % 2:
            attachments = [(old_height, levels[old_height][0], 1)]
        else:
            cutoff = stage - (stage & -stage)
            attachments = [
                (depth, vertex, capacity - len(children[vertex]))
                for depth in range(cutoff, old_height + 1)
                for vertex in levels[depth]
                if complete or not children[vertex]
            ]

        for depth, vertex, count in attachments:
            for _ in range(count):
                child = len(children)
                children.append([])
                children[vertex].append(child)
                levels[depth + 1].append(child)
        yield tuple(map(len, levels))


def depth_width(base, stage, depth):
    """Count nodes at a specified depth under the completion rule."""
    if base < 3 or stage < 0:
        raise ValueError("base must be at least 3 and stage must be nonnegative")
    if not 0 <= depth < stage:
        return 0

    block = 1 << (stage.bit_length() - 1)
    while depth >= block:
        depth -= block
        stage -= block
        block = 1 << (stage.bit_length() - 1)

    exponent = 0
    while depth:
        half = block // 2
        if depth <= half:
            depth -= 1
            exponent += 1
        else:
            depth -= half
        block = half
    return (base - 1)**exponent


def check(base, limit):
    complete = grow(base, limit, complete=True)
    literal = grow(base, limit, complete=False)
    for stage, (profile, literal_profile) in enumerate(zip(complete, literal)):
        expected_size = rebase(stage, base)
        expected_literal = (base - 1) * rebase(stage // 2, base) + (stage + 1) // 2
        if len(profile) != stage or sum(profile) != expected_size:
            raise AssertionError(("completion size", base, stage, profile, expected_size))
        if len(literal_profile) != stage or sum(literal_profile) != expected_literal:
            raise AssertionError(("literal size", base, stage, literal_profile, expected_literal))

        expected_profile = tuple(depth_width(base, stage, d) for d in range(stage))
        if profile != expected_profile:
            raise AssertionError(("depth profile", base, stage, profile, expected_profile))

        expected_histogram = Counter()
        for bit in range(stage.bit_length()):
            if (stage >> bit) & 1:
                for exponent in range(bit + 1):
                    expected_histogram[(base - 1)**exponent] += comb(bit, exponent)
        if Counter(profile) != expected_histogram:
            raise AssertionError(("width histogram", base, stage, profile, expected_histogram))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max-base", type=int, default=8)
    parser.add_argument("--stages", type=int, default=128)
    args = parser.parse_args()
    if args.max_base < 3 or args.stages < 0:
        parser.error("--max-base must be at least 3 and --stages must be nonnegative")
    for base in range(3, args.max_base + 1):
        check(base, args.stages)
        print(f"base {base}: stages 0 through {args.stages} verified", flush=True)


if __name__ == "__main__":
    main()
