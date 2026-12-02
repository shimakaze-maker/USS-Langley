# Proof of Rascoe's $(k-1)$-ary Rooted Tree Construction for OEIS A000695

This note proves the vertex count for John Tyler Rascoe’s illustrated rooted-tree construction in OEIS A000695. [English paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [OEIS A000695](https://oeis.org/A000695) · [Left to Solve](https://lefttosolve.com/p/oeis-a000695)

## Background

In [OEIS A000695](https://oeis.org/A000695), Rascoe conjectured that for every integer $k > 2$, the $n$-th sum of distinct powers of $k$ — i.e., $a_k(n)$ obtained by rebasing the binary representation of $n$ to base $k$ — equals the total number of nodes at stage $n$ of a dynamically growing $(k-1)$-ary rooted tree:

- **$n = 1$**: add the root (depth $0$).
- **$n > 1$ odd**: one leaf at depth $n - 2$ grows $1$ child (at depth $n - 1$).
- **$n > 1$ even**: every unfilled vertex of depth $d \ge n - 1 - \mathrm{A000225}(\mathrm{A001511}(n/2)) = n - 2^{\nu_2(n)}$ fills its remaining child slots up to capacity $k - 1$.

On [Left to Solve](https://lefttosolve.com/p/oeis-a000695), an earlier Lean 4 submission ([PR #35304](https://github.com/lefttosolve2/open-math-agents/pull/35304)) refuted only a literal leaf-only reading where vertices that grew $1$ child at an odd stage are never filled (giving $k^2 - k + 2$ nodes at $n = 4$ instead of $k^2$). An earlier counting proof for the illustrated rule appeared in [upstream issue #46008](https://github.com/lefttosolve2/open-math-agents/issues/46008).

## Main Result

We prove Rascoe's intended construction for all $k \ge 2$ and all $n \ge 1$ by counting vacant child positions at each depth. In the proof, writing $n = \sum_{j=1}^m 2^{e_j}$ ($e_1 > \dots > e_m \ge 0$) partitions the depth range $[0, n-1]$ into $m$ disjoint dyadic blocks $I_j(n)$ of lengths $2^{e_j}$ whose available child slot totals are exactly $(k-2)k^{e_j}$ for $j < m$ and $(k-2)k^{e_m} + 1$ for $j = m$.

## Files

- [English paper (PDF)](paper.pdf) and [LaTeX source](paper.tex), including the interval count and the leaf-only calculation.
- `verify.py` — Independent Python verification script testing the depth bound, deepest leaf count, interval sums, and total vertex count for $k \in \{2, 3, 4, 5, 6, 7, 8, 10\}$ and $1 \le n \le 1024$, plus the literal leaf-only counterexample formula.

## Running Verification

```bash
python3 verify.py
```
