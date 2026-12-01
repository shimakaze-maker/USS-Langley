import Std

namespace RestrictedPermutations

/-- Count completions of a partial assignment in row order. The low `n` bits of
    `used` record the target columns that are already occupied. -/
def countCompletions (n : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | remaining + 1, used =>
      let row := n - (remaining + 1)
      (List.range 4).foldl (fun total displacement =>
        let column := (row + displacement) % n
        if used.testBit column then total
        else total + countCompletions n remaining (used ||| (1 <<< column))) 0

/-- For `n ≥ 4`, count permutations with forward displacements in `{0, 1, 2, 3}`. -/
def count (n : Nat) : Nat := countCompletions n n 0

def a (n : Nat) : Nat := count n / 4

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem counts : count 4 = 24 ∧ count 5 = 44 ∧ count 6 = 80 ∧
    count 7 = 144 ∧ count 8 = 264 := by
  decide +kernel

theorem recurrence_counterexample_at_seven :
    a 7 ≠ a 6 + a 5 + a 4 - 2 := by
  obtain ⟨h4, h5, h6, h7, _⟩ := counts
  unfold a
  rw [h4, h5, h6, h7]
  decide

theorem recurrence_counterexample_at_eight :
    a 8 ≠ a 7 + a 6 + a 5 - 2 := by
  obtain ⟨_, h5, h6, h7, h8⟩ := counts
  unfold a
  rw [h5, h6, h7, h8]
  decide

#print axioms recurrence_counterexample_at_seven
#print axioms recurrence_counterexample_at_eight

end RestrictedPermutations
