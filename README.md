# A negative cycle missed by the minimum spanning tree test

The test in Left to Solve problem `mo-229156` checks the cycle formed by each non-tree edge and the unique tree path between its endpoints. A negative cycle can exist even when all these cycles have weight zero.

[English paper (PDF)](mo-229156/paper.pdf) · [LaTeX source](mo-229156/paper.tex)

## Counterexample

Take a simple undirected graph on four vertices with the following five edges.

| Edge | AB | BC | CD | AC | BD |
| --- | ---: | ---: | ---: | ---: | ---: |
| Weight | −3 | 1 | −3 | 2 | 2 |

The path A–B–C–D is a spanning tree of weight −5. Its edges are the three lightest. Any other spanning tree has three edges and replaces at least one of these edges, whose weights are at most 1, with an edge of weight 2. Thus the minimum spanning tree is unique.

The non-tree edge AC closes A–B–C–A with weight −3 + 1 + 2 = 0. The non-tree edge BD closes B–C–D–B with weight 1 − 3 + 2 = 0. The test reports no negative cycle.

Yet the simple cycle A–B–D–C–A has weight −3 + 2 − 3 + 2 = −2. Combining the two basic cycles removes their common positive edge BC. This also answers the original question about a transversal. The set of edges the test flags is empty, so it misses the negative cycle.

Whenever the test does flag an edge, its tree path and that edge form a negative simple cycle. Four vertices are minimal for a miss in a connected simple graph. With at most three vertices, any cycle is a triangle, and the spanning tree contains exactly two of its edges.

## Verification

`Counterexample.lean` checks the two basic cycles and the negative simple cycle, and enumerates every three-edge subset to verify that the displayed tree is the unique minimum. It uses Lean 4.33.1 and the standard library.

```sh
lean Counterexample.lean
```

The graph is a four-vertex instance of the shared-positive-path construction discussed in the original MathOverflow answer. [Left to Solve problem](https://lefttosolve.com/p/mo-229156) · [Original question and answer](https://mathoverflow.net/questions/229156/detecting-negative-cycles-in-undirected-graphs)
