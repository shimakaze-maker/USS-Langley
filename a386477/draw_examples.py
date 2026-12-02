#!/usr/bin/env python3
"""Generate the paper's vector figure. Requires Matplotlib."""

from math import cos, lcm, pi, sin, tau
from pathlib import Path

import matplotlib.pyplot as plt
from matplotlib.collections import LineCollection
from matplotlib.patches import Circle


def draw(ax, types):
    grid = lcm(*(vertices for vertices, _ in types))
    radii = [1 / cos(pi * step / vertices) for vertices, step in types]
    colors = ("#1A6285", "#C05A26")
    for figure, ((vertices, step), radius) in enumerate(zip(types, radii)):
        phase = figure / (len(types) * grid) - step / (2 * vertices)
        points = [
            (radius * cos(tau * (phase + j / vertices)),
             radius * sin(tau * (phase + j / vertices)))
            for j in range(vertices)
        ]
        segments = [(points[j], points[(j + step) % vertices]) for j in range(vertices)]
        ax.add_collection(LineCollection(segments, colors=colors[figure], linewidths=1.2))

    ax.add_patch(Circle((0, 0), 1, fill=False, linestyle=(0, (3, 3)),
                        linewidth=0.8, edgecolor="#76818A"))
    limit = max(radii) * 1.04
    ax.set(xlim=(-limit, limit), ylim=(-limit, limit), aspect="equal")
    ax.set_axis_off()


def main():
    fig, axes = plt.subplots(1, 2, figsize=(6.4, 3.05), layout="constrained")
    draw(axes[0], [(6, 2), (6, 2)])
    draw(axes[1], [(5, 2), (6, 2)])
    axes[0].set_title("Two hexagrams · 38 regions", fontsize=11, pad=8)
    axes[1].set_title("Pentagram and hexagram · 33 regions", fontsize=11, pad=8)
    output = Path(__file__).resolve().parent / "examples.pdf"
    fig.savefig(output, metadata={"Creator": "Matplotlib", "CreationDate": None})


if __name__ == "__main__":
    main()
