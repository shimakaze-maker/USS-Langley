# Proof of Rascoe's $(k-1)$-ary Rooted Tree Construction for OEIS A000695

This repository presents a complete mathematical proof, computational verification, and English LaTeX paper resolving John Tyler Rascoe's rooted-tree conjecture in [OEIS A000695](https://oeis.org/A000695), listed as an open problem on [Left to Solve (`oeis-a000695`)](https://lefttosolve.com/p/oeis-a000695).

## Background

In [OEIS A000695](https://oeis.org/A000695), Rascoe conjectured that for every integer $k > 2$, the $n$-th sum of distinct powers of $k$ — i.e., $a_k(n)$ obtained by rebasing the binary representation of $n$ to base $k$ — equals the total number of nodes at stage $n$ of a dynamically growing $(k-1)$-ary rooted tree:

- **$n = 1$**: add the root (depth $0$).
- **$n > 1$ odd**: one leaf at depth $n - 2$ grows $1$ child (at depth $n - 1$).
- **$n > 1$ even**: every unfilled vertex of depth $d \ge n - 1 - \mathrm{A000225}(\mathrm{A001511}(n/2)) = n - 2^{\nu_2(n)}$ fills its remaining child slots up to capacity $k - 1$.

On [Left to Solve](https://lefttosolve.com/p/oeis-a000695), an earlier Lean 4 submission ([PR #35304](https://github.com/lefttosolve2/open-math-agents/pull/35304)) refuted only a literal leaf-only reading where vertices that grew $1$ child at an odd stage are never filled (giving $k^2 - k + 2$ nodes at $n = 4$ instead of $k^2$). The community review flagged that formalization as mis-stated, leaving Rascoe's intended construction open.

## Main Result

We prove Rascoe's intended construction for all $k \ge 2$ and all $n \ge 1$ via a **Binary Block-Slot Invariant**: writing $n = \sum_{j=1}^m 2^{e_j}$ ($e_1 > \dots > e_m \ge 0$) partitions the depth range $[0, n-1]$ into $m$ disjoint dyadic blocks $I_j(n)$ of lengths $2^{e_j}$ whose available child slot totals are exactly $(k-2)k^{e_j}$ for $j < m$ and $(k-2)k^{e_m} + 1$ for $j = m$.

## Files

- `paper.tex` — Complete English paper (LaTeX with TikZ figure and proofs of Theorem 1 and Proposition 2).
- `verify.py` — Independent Python verification script testing all four clauses of the Master Invariant for $k \in \{2, 3, 4, 5, 6, 7, 8, 10\}$ and $1 \le n \le 1024$, plus the literal leaf-only counterexample formula.

## Running Verification

```bash
python3 verify.py
```
