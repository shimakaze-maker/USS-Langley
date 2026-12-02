# Cyclically Sheared Prime Labelings of Composite-Even Planar Grid Graphs

An original constructive proof, English research paper, Python verifier, and Lean 4 specification addressing the open problem **[Prime labelings of grid graphs (`grid-prime-labeling`)](https://lefttosolve.com/p/grid-prime-labeling)** (Sundaram, Ponraj, and Somasundaram, 2006).

## Main Result

Let $q \ge 11$ be an odd prime and let $\operatorname{lpf}(2q+1)$ denote the least prime factor of $2q+1$.

> **Theorem 1 (Cyclically Sheared Prime-Swap Construction).** For every odd prime $q \ge 11$ and every integer $1 \le n \le \min\big(q+1,\ \operatorname{lpf}(2q+1) - 1\big)$, the composite-even planar grid graph $P_{q+1} \times P_n$ admits an explicit, loop-free prime labeling.

### Key Corollaries
1. **Sophie Germain Grids (Full Range $1 \le n \le q+1$):** For every Sophie Germain prime $q \ge 3$ and all $1 \le n \le q+1$ (including all composite-even square grids $P_{q+1} \times P_{q+1}$), $P_{q+1} \times P_n$ admits a prime labeling—removing the $(q+1)^2+1$ primality and $q \equiv 3, 9 \pmod{10}$ restrictions of Kanetkar (2009).
2. **Unconditional Infinite Family (via Dirichlet's Theorem):** For every integer $N \ge 1$, there exist unconditionally infinitely many composite even integers $m = q + 1$ such that $P_m \times P_n$ admits a prime labeling for all $1 \le n \le N$.

## Repository Structure

```
prime-labeling-sheared-grids/
├── README.md
├── LICENSE
├── paper/
│   ├── sheared_prime_labelings.tex   # Publication-ready English LaTeX manuscript (with TikZ diagram)
├── src/
│   └── sheared_prime_labeling.py     # Closed-form generator & exhaustive verifier
└── lean/
    └── ShearedPrimeLabeling.lean     # Lean 4 specification matching OMA.S_grid_prime_labeling
```

## Quick Verification

```bash
# Run exhaustive check across all primes 11 <= q <= 200
python3 src/sheared_prime_labeling.py --benchmark 200

# Generate and verify the 510 x 510 composite-even square grid (260,100 vertices)
python3 src/sheared_prime_labeling.py --q 509 --n 510
```

## Status on Left to Solve

`lefttosolve.com/p/grid-prime-labeling` tracks the universal Lean 4 conjecture `∀ m n : ℕ, ...` (`OMA.S_grid_prime_labeling.main`). Because the universal conjecture for all $(m, n)$ remains open, this work does **not** close the universal ticket; rather, it resolves an unconditional infinite family of composite-even grids and provides a modular reduction lemma and English preprint ready for GitHub / arXiv publication.
