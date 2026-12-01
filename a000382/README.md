# Four-displacement permutations and OEIS A000382

This note answers the [Left to Solve problem on OEIS A000382](https://lefttosolve.com/p/oeis-a000382). Let $a_n$ be one quarter of the number of permutations of $\mathbb{Z}/n\mathbb{Z}$ with forward displacements in $\{0,1,2,3\}$. The recurrence with constant term $-2$ fails at $n=7$, where $a_7=36$ and $a_6+a_5+a_4-2=35$. It also fails at $n=8$, the first index covered by the site's Lean statement.

The corrected recurrence is

$$
a_n=a_{n-1}+a_{n-2}+a_{n-3}-1\qquad(n\ge 7).
$$

The paper proves this by classifying the permutations by total forward displacement. It also gives the count of winding-one permutations with a prescribed number of moved points. The total count has a classical formula due to [Mendelsohn](https://doi.org/10.4153/CMB-1961-005-4), and the corrected recurrence was previously recorded in [Open Math Agents issue #114161](https://github.com/lefttosolve2/open-math-agents/issues/114161).

## Paper and verification

- [English paper (PDF)](paper.pdf) and [LaTeX source](paper.tex)
- [Lean certificate](Counterexample.lean) for the counterexamples at $n=7$ and $n=8$
- [Python enumerator](verify.py) for an independent check at $4\le n\le12$

From the repository root, run the following commands with Python 3.9 or later and Elan. The `lean-toolchain` file pins Lean 4.33.1. The Lean file imports only the standard library.

```sh
python3 verify.py
lean Counterexample.lean
```

With a TeX Live installation, rebuild the paper using `latexmk -pdf paper.tex`.
