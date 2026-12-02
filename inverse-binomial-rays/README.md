# Root-logarithm formulas for reciprocal binomial series

[English research note (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Verification code](verify.py)

This note answers the integral and root-logarithm questions in the original
post behind Left to Solve card `mse-2084716`. Its contiguous hypergeometric
families share a Beta-integral proof. In the linked third question,
the integral of `1 / (x³ − x + 1)²` over `[1, ∞)` equals
`C₃ − 1`. The corrected value is `C₃ = 1.2429661329654611755950…`.
[Left to Solve card](https://lefttosolve.com/p/mse-2084716) ·
[Original questions](https://math.stackexchange.com/q/2084716) ·
[Third integral](https://math.stackexchange.com/q/2091474)

For arbitrary positive integer slopes `a,b`, the paper evaluates
reciprocal-binomial generating functions using the roots of
`x^(a+b) − z(x−1)^a`. It derives the rational part of the unweighted sum,
`z/(R−z)` with `R = (a+b)^(a+b)/(a^a b^b)`, an explicit Stieltjes density
and cut jump, critical asymptotics, and exact rational truncation bounds.
The references credit prior Beta-integral methods and earlier special cases.

## Reproduce the checks

Run with Python 3 and `mpmath` 1.3.0.

```sh
python -m pip install mpmath==1.3.0
python verify.py
```

The script checks 480 exact coefficient equalities, verifies numerical
values by independent quadrature and root evaluation, and encloses the
displayed cubic values in exact rational intervals. The paper contains
the proofs for arbitrary parameters. The catalog's Lean statement covers
the two cubic coefficient identities, which appear as special cases
in the paper.

Build the PDF with `latexmk -pdf paper.tex`.
