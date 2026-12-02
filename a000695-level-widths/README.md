# The Leaf-Only Deficit and Level Widths in Rascoe's Rooted Tree Growth

[English paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Verification code](verify.py)

Rascoe's tree problem asks whether a rooted tree can grow so that its size at stage (n) equals (R_k(n)), the value of the binary digits of (n) read in base (k). The wording expands only eligible leaves, while the illustration also fills vacant child slots at eligible parents that already have a child. [Left to Solve problem](https://lefttosolve.com/p/oeis-a000695) · [OEIS A000695](https://oeis.org/A000695) · [Rascoe's illustration](https://oeis.org/A000695/a000695.jpg)

The paper proves three extensions for every integer (kge 3).

- **Exact deficit.** The leaf-only rule falls short by (R_k(lfloor n/2
floor)-lfloor n/2
floor) at stage (n). The deficit is positive at every stage from 4 onward.
- **Uniqueness.** Among updates with the prescribed odd stages, even-stage depth cutoff and child capacity, the target sizes force all eligible slots to be filled.
- **Level widths.** At stage (2^t), exactly (inom{t}{j}) depths contain ((k-1)^j) vertices. The binary digits of an arbitrary stage determine how to combine the histograms. The paper also gives a logarithmic-step algorithm for querying a single width.

The known leaf-only counterexample and earlier proofs of the illustrated rule's total vertex count are credited in the paper. [Lean disproof](https://github.com/lefttosolve2/open-math-agents/pull/35304) · [Earlier proof](https://github.com/lefttosolve2/open-math-agents/issues/46008) · [Companion paper](../a000695/paper.pdf)

Run the explicit-tree verification with Python 3.

```sh
python3 verify.py
```

The default range covers bases 3 through 8 and stages 0 through 128 and checks both tree sizes and the completion depth profiles against the formulas. Compile the LaTeX source with two runs of `pdflatex paper.tex`.
