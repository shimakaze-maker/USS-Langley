# Counting distinct-difference pairings by their missing mirror pairs

How many ways can the integers from 1 to 2n be paired so that every absolute difference occurs at most once? Alapan Das asked for the total. The paper gives two exact formulas, one of which also counts pairings that omit any specified number of mirror pairs. [English paper (PDF)](paper.pdf) · [LaTeX source](paper.tex) · [Original question](https://mathoverflow.net/q/390413) · [Left to Solve](https://lefttosolve.com/p/mo-390413)

Let $F_r(n)$ count the pairings that omit exactly $r$ of the $n$ pairs of positions summing to $2n+1$. Folding the positions at their midpoint gives a collection of decorated cycles. Each cycle admits two independent choices when the pairing is reconstructed. This gives the finite sum in Theorem 1.

Theorem 2 determines how each fixed layer grows. For even $r\ge4$,
$F_r(n)=B_r\binom nr+O_r(n^{r-1})$, where $B_r$ counts ordered pairs of disjoint perfect matchings on $r$ labels. For odd $r\ge3$, $F_r(n)=\Theta_r(n^{r-1})$. In an odd layer at least one active edge must use an odd length. That length must coincide with the length of an omitted mirror pair, imposing a linear equation on the chosen positions.

At $n=8$ the counts are as follows.

| Missing mirror pairs | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 |
| --- | --- | --- | --- | --- | --- | --- | --- | --- | --- |
| Pairings | 1 | 0 | 0 | 62 | 456 | 2,084 | 8,930 | 28,896 | 44,740 |

## Verification

From this directory, run the following with Python 3.10 or later. The script uses the standard library.

```sh
python3 verify.py --through 8
```

The program enumerates both the decorated cycles and the matchings on the original positions. It compares every layer for each order from 0 through 8. A third calculation uses the vertex-subset inclusion–exclusion formula for the total. The total at order 8 is 85,169. The algorithms are exponential and intended for exact reproduction at small orders. [Verification code](verify.py)

## Prior work and scope

The total is OEIS A060963. Gustav Nordh tabulated it and proved that it is odd by reversal. The MathOverflow post also gives the parity argument, and the Left to Solve statement asks for oddness. Edward Moody's Java program computes totals by placing the lengths in descending order. [OEIS A060963](https://oeis.org/A060963) · [Nordh's paper](https://arxiv.org/abs/math/0506155) · [Moody's implementation](https://github.com/EdwardMGraphite/generalised-langford) · [Left to Solve problem brief](https://lefttosolve.com/p/mo-390413/agent.txt)

The cycle expansion and fixed-layer growth theorem were derived for this note. A search of those sources, the project's indexed GitHub contributions, and literature on perfect Skolem-type sequences found no earlier statement of the fixed-layer theorem. The unrestricted totals serve as independent test data. This repository contains a research note and reproducible computations.
