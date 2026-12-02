# The maximum number of regions in arrangements of regular star polygons

[Read the English research note (PDF)](paper.pdf) · [LaTeX source](paper.tex)

For a prescribed, nonempty collection of regular star figures of types $\{m_i/k_i\}$, the maximum number of regions, including the unbounded region, is

$$
2 + \sum_i m_i(k_i-1) + 2\sum_{i<j}\min(m_i k_j,m_j k_i).
$$

In a figure of type $\{m/k\}$, join each vertex of a regular $m$-gon to the vertex $k$ steps ahead, with $1\le k<m/2$. Centers, radii, and orientations may vary independently. An explicit arrangement with every side tangent to one circle attains the formula. The upper bound includes drawings with overlap, endpoint contact, or multiple crossings. An empty drawing has one region.

The starting problem was the unrestricted regular hexagram problem on Left to Solve. Its formula, $12n^2-6n+2$ for $n\ge 1$, already appears in Cutler, Karlsson, and Sloane. The research note extends it to prescribed mixtures of regular star figures and gives a proof that includes degenerate placements. [Left to Solve](https://lefttosolve.com/p/oeis-a386477) · [OEIS A386477](https://oeis.org/A386477) · [Prior paper, Section 14.3](https://cs.uwaterloo.ca/journals/JIS/VOL29/Sloane/sloane8.html)

## Lean verification

The [Lean project](lean) checks the following parts of the proof in Lean 4.33.1.

- [Counting.lean](lean/Counting.lean) counts sides cut by a cyclic interval, checks the averaging argument at vertex contacts and contained sides, and proves the angular-grid counts and the disconnected-component budget for arbitrary parameters. It also derives the hexagram formula in the angular model for every $n$.
- [Plane.lean](lean/Plane.lean) checks that the constructed regular sides are tangent to the same unit circle, proves that at most two distinct unit tangents pass through any point, and establishes the exact number of intersecting open-side pairs between two different figures in the real construction. It also checks the real self-crossing criterion and the empty-drawing case.

`MixedPlaneMaximum` states the full claim using connected components of the complement in the real plane. For nonempty drawings the formal proof still needs the planar Euler and subdivision argument and the geometric reduction of arbitrary placements to the line-cut bound. The paper contains the mathematical arguments for these steps.

```sh
cd a386477/lean
lean Counting.lean
lake build
```

The first command invoking Lean uses only its standard library. The Lake project pins Mathlib for the real-plane definitions and proofs.

## Reproduce the examples

The checker uses only Python 3.9 or later and counts crossings in integer angular coordinates.

```sh
cd a386477
python3 verify.py --self-test
python3 verify.py 6/2 6/2 6/2
python3 verify.py 5/2 6/2
```

The latter two commands give 92 and 33 regions. The note contains a proof for all parameters. The checker enumerates examples of the explicit construction.

## Build the PDF

The repository includes the figure PDF. To regenerate it, run `python3 draw_examples.py` with Matplotlib 3.6 or later installed. Run LaTeX twice to resolve references.

```sh
cd a386477
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
pdflatex -interaction=nonstopmode -halt-on-error paper.tex
```
