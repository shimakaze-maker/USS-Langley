# Cyclically Sheared Prime Labelings of Composite-Even Planar Grid Graphs

An original constructive proof, English research paper, Python verifier, and Lean 4 specification addressing the original conjecture **[Prime labelings of grid graphs (`grid-prime-labeling`)](https://lefttosolve.com/p/grid-prime-labeling)** (Sundaram, Ponraj, and Somasundaram, 2006).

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

## Status on Left to Solve (updated 21 December 2026)

The universal planar conjecture has since been proved in [Serraj's preprint](https://arxiv.org/abs/2612.12601) and [accepted Lean PR #170862](https://github.com/lefttosolve2/open-math-agents/pull/170862) by @passhatk; statement review is ongoing. The earlier research here is an explicit construction for a restricted family, not a solution of the universal conjecture. The file `lean/ShearedPrimeLabeling.lean` is a specification with an unfinished `sorry`, not a completed formal proof. The earlier no-`sorry` claim in issue #180974 was incorrect.

## New: optimal repairs and periodic boundaries

The follow-up research (21 December 2026, AI-assisted) proves an exact minimum number of transpositions and changed vertices for this fixed cyclically sheared baseline, extends the optimal construction to cylinders, and derives an exact even-width torus criterion for the same labeling. These results have mathematical proofs and computational checks; they have not been Lean-verified or peer reviewed.

- [Optimal sheared-cylinder construction and proof](optimal-repair/Optimal_Sheared_Cylinder.md)
- [Reproducible Python cylinder checker](optimal-repair/verify_sheared_cylinder.py)
- [Even-width torus criterion and checker](optimal-repair/Even_Width_Torus_Appendix.md)
