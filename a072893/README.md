# Exact orbit classification for OEIS A072893

[English paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Lean proof](OrbitClassification.lean) · [Integer verification](verify.py)

Start with `u₁ = 1` and `u₂ = x`. When the last two terms have the same parity, their average is the next term. When their parities differ, the next term is the latest term minus the previous one. This is the recurrence printed in the original entry. [OEIS A072893](https://oeis.org/A072893) · [Left to Solve problem](https://lefttosolve.com/p/oeis-a072893)

| Seed `x mod 7` | Eventual orbit |
| --- | --- |
| 1, 2, 6 | Constant 1 |
| 0, 4, 5 | Constant −1 |
| 3 | The cycle `1, 3, 2, −1, −3, −2`, up to rotation |

For the increasing enumeration of positive seeds reaching 1, the one-based formulas are `a(3q+1) = 7q+1`, `a(3q+2) = 7q+2), and `a(3q+3) = 7q+6` for `q ≥ 0`. Thus the density is **3/7**, the ratio `a(n)/n` tends to **7/3**, and the consecutive gaps repeat **1, 4, 2**. The seed 10 gives a counterexample to the proposed orbit list.

## Proof

The return map to pairs of odd integers decreases the lexicographic triple `(max(|a|, |b|, |a−b|), |b|, |b−3a|)` outside the cycle representatives. A parity-corrected quadratic character of `a+2b` modulo seven then selects the eventual orbit. The paper also shows how to classify arbitrary integer pairs by rescaling.

Left to Solve records an earlier refutation connected with a discrepancy at an early index, as well as a shorter submission. The contribution here is the all-seed orbit classification and the resulting closed form. The paper and proofs were developed by OpenAI Codex. [Statement audit](https://lefttosolve.com/p/oeis-a072893) · [Earlier submission](https://github.com/lefttosolve2/open-math-agents/pull/73242) · [Shorter submission](https://github.com/lefttosolve2/open-math-agents/pull/97244)

## Reproduce

Run from this directory.

```sh
lean OrbitClassification.lean
python3 verify.py
latexmk -pdf -interaction=nonstopmode -halt-on-error paper.tex
```

The standalone Lean file uses the pinned Lean 4.19.0 toolchain and requires no Mathlib. Its axiom checks cover the orbit classification, eventual constancy, exact enumeration, gap formula, and the integer error bound that implies the ratio limit. The Python checker runs direct integer iterations for 100,000 positive seeds and 58,081 signed starting pairs at the default bounds.
