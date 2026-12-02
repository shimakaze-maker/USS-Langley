#!/usr/bin/env python3
"""Enumerate the paper's construction in exact integer angular coordinates."""

import argparse
from itertools import combinations, combinations_with_replacement
from math import lcm


def verify(types: list[tuple[int, int]]) -> int:
    """Return the number of regions after checking the crossing counts."""
    if not types:
        return 1

    # One turn is "period" ticks. Figure i has phase i ticks.
    period = len(types) * lcm(*(vertices for vertices, _ in types))
    sides = []
    for figure, (vertices, step) in enumerate(types):
        spacing = period // vertices
        for edge in range(vertices):
            sides.append((figure, figure + edge * spacing, step * spacing))

    crossings = [[0] * len(types) for _ in types]
    for (i, angle_a, limit_a), (j, angle_b, limit_b) in combinations(sides, 2):
        difference = (angle_a - angle_b) % period
        separation = min(difference, period - difference)
        if separation == 0 or (i != j and separation in (limit_a, limit_b)):
            raise AssertionError("Coincident tangent or contact at an endpoint")
        if separation < min(limit_a, limit_b):
            crossings[i][j] += 1

    for i, (vertices_i, step_i) in enumerate(types):
        if crossings[i][i] != vertices_i * (step_i - 1):
            raise AssertionError(f"Unexpected self-crossing count for figure {i + 1}")
        for j in range(i + 1, len(types)):
            vertices_j, step_j = types[j]
            expected = 2 * min(vertices_i * step_j, vertices_j * step_i)
            if crossings[i][j] != expected:
                raise AssertionError(f"Unexpected crossing count for figures {i + 1} and {j + 1}")

    # The union is connected. Each crossing adds one vertex and two edges.
    total_crossings = sum(map(sum, crossings))
    vertices = len(sides) + total_crossings
    edges = len(sides) + 2 * total_crossings
    return 2 - vertices + edges


def parse_type(value: str) -> tuple[int, int]:
    try:
        vertices, step = map(int, value.split("/"))
    except ValueError as error:
        raise argparse.ArgumentTypeError("Use m/k, for example 6/2.") from error
    if step < 1 or 2 * step >= vertices:
        raise argparse.ArgumentTypeError("A type requires 1 <= k < m/2.")
    return vertices, step


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("types", type=parse_type, nargs="*", help="Star types m/k.")
    parser.add_argument("--self-test", action="store_true", help="Check examples and all small pairs.")
    args = parser.parse_args()

    if args.self_test:
        examples = [
            ([], 1),
            ([(6, 2)], 8),
            ([(6, 2)] * 2, 38),
            ([(6, 2)] * 3, 92),
            ([(5, 2), (6, 2)], 33),
            ([(4, 1), (5, 2), (6, 2)], 55),
        ]
        for types, expected in examples:
            if verify(types) != expected:
                raise AssertionError(f"Unexpected region count for {types}")

        small_types = [(m, k) for m in range(3, 15) for k in range(1, (m + 1) // 2)]
        count = 0
        for pair in combinations_with_replacement(small_types, 2):
            verify(list(pair))
            count += 1
        print(f"Checked {len(examples)} examples and {count} pairs exactly.")

    if args.types or not args.self_test:
        print(f"Regions in the construction: {verify(args.types)}")


if __name__ == "__main__":
    main()
