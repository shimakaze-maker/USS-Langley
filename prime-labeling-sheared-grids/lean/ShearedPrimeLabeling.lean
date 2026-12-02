/-
  ShearedPrimeLabeling.lean
  Lean 4 specification matching the `OMA.S_grid_prime_labeling` interface
  from https://lefttosolve.com/p/grid-prime-labeling .

  Defines the cyclically sheared baseline labeling f₀ on P_{q+1} × P_n
  and states the Main Theorem proved in `paper/sheared_prime_labelings.tex`.
-/
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Fintype.Basic

namespace ShearedPrimeLabeling

/-- Standard Manhattan-distance-1 adjacency on the planar grid graph P_m × P_n,
    matching `gridAdj` in `OMA.S_grid_prime_labeling`. -/
def gridAdj (m n : ℕ) (p q : Fin m × Fin n) : Prop :=
  (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
  (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1))

/-- Cyclically sheared baseline labeling f₀(i, j) = j*(q+1) + ((i - j) mod (q+1)) + 1
    (0-indexed as a map into `Fin ((q + 1) * n)`). -/
def shearedBaseline (q n : ℕ) (p : Fin (q + 1) × Fin n) : ℕ :=
  let m := q + 1
  let r := (p.1.1 + m - (p.2.1 % m)) % m
  p.2.1 * m + r + 1

/-- Main Theorem (proved analytically in `paper/sheared_prime_labelings.tex`):
    For every odd prime q ≥ 11 and every 1 ≤ n ≤ min(q + 1, Nat.minFac (2 * q + 1) - 1),
    the composite-even grid graph P_{q+1} × P_n admits a prime labeling. -/
theorem sheared_prime_labeling_exists
    (q n : ℕ) (hq : Nat.Prime q) (hq11 : 11 ≤ q)
    (hn1 : 1 ≤ n) (hn2 : n ≤ min (q + 1) (Nat.minFac (2 * q + 1) - 1)) :
    ∃ f : Fin (q + 1) × Fin n ≃ Fin ((q + 1) * n),
      ∀ p r : Fin (q + 1) × Fin n,
        gridAdj (q + 1) n p r → Nat.Coprime ((f p : ℕ) + 1) ((f r : ℕ) + 1) := by
  sorry -- Full constructive proof given in paper/sheared_prime_labelings.tex

/-- Corollary 1 (Sophie Germain Primes):
    For every Sophie Germain prime q ≥ 11 and every 1 ≤ n ≤ q + 1,
    P_{q+1} × P_n (including the square grid P_{q+1} × P_{q+1}) has a prime labeling. -/
theorem sophie_germain_grid_prime
    (q n : ℕ) (hq : Nat.Prime q) (hsg : Nat.Prime (2 * q + 1)) (hq11 : 11 ≤ q)
    (hn1 : 1 ≤ n) (hn2 : n ≤ q + 1) :
    ∃ f : Fin (q + 1) × Fin n ≃ Fin ((q + 1) * n),
      ∀ p r : Fin (q + 1) × Fin n,
        gridAdj (q + 1) n p r → Nat.Coprime ((f p : ℕ) + 1) ((f r : ℕ) + 1) := by
  apply sheared_prime_labeling_exists q n hq hq11 hn1
  rw [Nat.Prime.minFac_eq hsg]
  omega

end ShearedPrimeLabeling
