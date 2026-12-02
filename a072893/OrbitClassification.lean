import Lean

/-!
# Orbit classification for OEIS A072893

The recurrence below averages equal-parity pairs and subtracts otherwise.
A descending lexicographic rank proves termination at a cycle representative.
A parity-corrected character modulo seven identifies that cycle.
-/

namespace A072893

abbrev State := Int × Int

def step (p : State) : State :=
  let (a, b) := p
  (b, if a % 2 = b % 2 then (a + b) / 2 else b - a)

def iterate : Nat → State → State
  | 0, p => p
  | n + 1, p => iterate n (step p)

def primitive (p : State) : Prop :=
  ∀ d : Int, d ∣ p.1 → d ∣ p.2 → d ∣ (1 : Int)

private theorem unit_of_dvd_one {d : Int} (h : d ∣ (1 : Int)) :
    d = 1 ∨ d = -1 := by
  by_cases hn : 0 ≤ d
  · exact Or.inl (Int.eq_one_of_dvd_one hn h)
  · have hd : -d ∣ (1 : Int) := Int.neg_dvd.mpr h
    have he := Int.eq_one_of_dvd_one (by omega) hd
    exact Or.inr (by omega)

private theorem primitive_step {p : State} (hp : primitive p) : primitive (step p) := by
  obtain ⟨a, b⟩ := p
  intro d hfirst hsecond
  change d ∣ b at hfirst
  apply hp d _ hfirst
  by_cases h : a % 2 = b % 2
  · simp [step, h] at hsecond
    have hm : d ∣ 2 * ((a + b) / 2) :=
      Int.dvd_trans hsecond (Int.dvd_mul_left _ _)
    have hd := Int.dvd_sub hm hfirst
    rwa [show 2 * ((a + b) / 2) - b = a by omega] at hd
  · simp [step, h] at hsecond
    have hd := Int.dvd_sub hfirst hsecond
    rwa [show b - (b - a) = a by omega] at hd

private theorem has_odd {a b : Int} (hp : primitive (a, b)) :
    a % 2 = 1 ∨ b % 2 = 1 := by
  by_cases ha : a % 2 = 1
  · exact Or.inl ha
  by_cases hb : b % 2 = 1
  · exact Or.inr hb
  have hda : (2 : Int) ∣ a := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  have hdb : (2 : Int) ∣ b := Int.dvd_iff_emod_eq_zero.mpr (by omega)
  exact False.elim ((by decide : ¬ (2 : Int) ∣ 1) (hp 2 hda hdb))

def height (p : State) : Nat :=
  max p.1.natAbs (max p.2.natAbs (p.1 - p.2).natAbs)

/-- Rank used for returns to odd pairs. -/
def rank (p : State) : Nat × Nat × Nat :=
  (height p, p.2.natAbs, (p.2 - 3 * p.1).natAbs)

def oddReturn (a b : Int) : State :=
  let c := (a + b) / 2
  if c % 2 = 1 then (b, c) else (c - b, -b)

def returnTime (a b : Int) : Nat :=
  if ((a + b) / 2) % 2 = 1 then 1 else 3

private theorem return_iterate {a b : Int} (ha : a % 2 = 1) (hb : b % 2 = 1) :
    iterate (returnTime a b) (a, b) = oddReturn a b := by
  let c := (a + b) / 2
  by_cases hc : c % 2 = 1
  · simp [returnTime, oddReturn, iterate, step, ha, hb, show ((a + b) / 2) % 2 = 1 from hc]
  · have hce : c % 2 = 0 := by omega
    have hd : (c - b) % 2 = 1 := by omega
    simp [returnTime, oddReturn, iterate, step, ha, hb, ← show c = (a + b) / 2 from rfl,
      hc, hce, hd, show c - b - c = -b by omega]

private theorem return_odd {a b : Int} (hb : b % 2 = 1) :
    (oddReturn a b).1 % 2 = 1 ∧ (oddReturn a b).2 % 2 = 1 := by
  dsimp [oddReturn]
  split <;> simp_all <;> omega

private theorem height_return_eq {a b : Int} (hc : ((a + b) / 2) % 2 ≠ 1) :
    height (oddReturn a b) = height (b, (a + b) / 2) := by
  simp [oddReturn, hc, height]
  omega

private theorem return_descends {a b : Int} (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hab : a ≠ b) (hline : b ≠ 3 * a) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)) (rank (oddReturn a b)) (rank (a, b)) := by
  let c := (a + b) / 2
  have hcabs : c.natAbs < max a.natAbs b.natAbs := by
    dsimp [c]
    omega
  have hdiff : (b - c).natAbs < (a - b).natAbs := by
    dsimp [c]
    omega
  have hplateau (he : height (b, c) = height (a, b)) :
      b.natAbs = height (a, b) := by
    have hs : (b - c).natAbs < height (a, b) := by
      change (b - c).natAbs < max a.natAbs (max b.natAbs (a - b).natAbs)
      omega
    simp [height] at he ⊢
    omega
  have hmono : height (b, c) ≤ height (a, b) := by
    simp [height]
    omega
  by_cases hc : c % 2 = 1
  · have hreturn : oddReturn a b = (b, c) := by simp [oddReturn, ← show c = (a + b)/2 from rfl, hc]
    rw [hreturn]
    by_cases hlt : height (b, c) < height (a, b)
    · exact Prod.Lex.left _ _ hlt
    · have he : height (b, c) = height (a, b) := by omega
      have hbheight := hplateau he
      have hsmall : c.natAbs < b.natAbs := by
        simp [height] at hbheight
        omega
      unfold rank
      rw [he]
      exact Prod.Lex.right _ (Prod.Lex.left _ _ hsmall)
  · have hreturn : oddReturn a b = (c - b, -b) := by
      simp [oddReturn, ← show c = (a + b)/2 from rfl, hc]
    have heq : height (oddReturn a b) = height (b, c) := height_return_eq hc
    by_cases hlt : height (oddReturn a b) < height (a, b)
    · exact Prod.Lex.left _ _ hlt
    · have he : height (oddReturn a b) = height (a, b) := by omega
      have hsmall : (-b - 3 * (c - b)).natAbs < (b - 3 * a).natAbs := by
        dsimp [c]
        omega
      unfold rank
      rw [he]
      change Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))
        (height (a, b), (oddReturn a b).2.natAbs, ((oddReturn a b).2 - 3 * (oddReturn a b).1).natAbs)
        (height (a, b), b.natAbs, (b - 3 * a).natAbs)
      rw [hreturn]
      simp only [Int.natAbs_neg]
      exact Prod.Lex.right _ (Prod.Lex.right _ hsmall)

private theorem iterate_add (m n : Nat) (p : State) :
    iterate (m + n) p = iterate n (iterate m p) := by
  induction m generalizing p with
  | zero => simp [iterate]
  | succ m ih => simpa only [Nat.succ_add, iterate] using ih (step p)

private theorem primitive_iterate {p : State} (hp : primitive p) (n : Nat) :
    primitive (iterate n p) := by
  induction n generalizing p with
  | zero => exact hp
  | succ n ih => exact ih (primitive_step hp)

def terminal (p : State) : Prop :=
  p = (1, 1) ∨ p = (-1, -1) ∨ p = (1, 3) ∨ p = (-1, -3)

private theorem terminal_diag {a b : Int} (hp : primitive (a, b)) (h : a = b) :
    terminal (a, b) := by
  subst b
  rcases unit_of_dvd_one (hp a (Int.dvd_refl a) (Int.dvd_refl a)) with h | h
  · simp [terminal, h]
  · simp [terminal, h]

private theorem terminal_line {a b : Int} (hp : primitive (a, b)) (h : b = 3 * a) :
    terminal (a, b) := by
  subst b
  rcases unit_of_dvd_one (hp a (Int.dvd_refl a) (Int.dvd_mul_left 3 a)) with h | h
  · simp [terminal, h]
  · simp [terminal, h]

private theorem reach_terminal_odd (a b : Int) (ha : a % 2 = 1) (hb : b % 2 = 1)
    (hp : primitive (a, b)) : ∃ n, terminal (iterate n (a, b)) := by
  by_cases ht : terminal (a, b)
  · exact ⟨0, ht⟩
  · have hab : a ≠ b := fun h => ht (terminal_diag hp h)
    have hline : b ≠ 3 * a := fun h => ht (terminal_line hp h)
    let q := oddReturn a b
    have hq : iterate (returnTime a b) (a, b) = q := return_iterate ha hb
    have hprim : primitive q := hq ▸ primitive_iterate hp (returnTime a b)
    have hodd := return_odd (a := a) hb
    obtain ⟨n, hn⟩ := reach_terminal_odd q.1 q.2 hodd.1 hodd.2 hprim
    exact ⟨returnTime a b + n, by simpa [iterate_add, hq] using hn⟩
termination_by rank (a, b)
decreasing_by
  exact return_descends ha hb hab hline

private theorem enters_odd {a b : Int} (hp : primitive (a, b)) :
    ∃ n, (iterate n (a, b)).1 % 2 = 1 ∧ (iterate n (a, b)).2 % 2 = 1 := by
  by_cases ha : a % 2 = 1
  · by_cases hb : b % 2 = 1
    · exact ⟨0, ha, hb⟩
    · have hbe : b % 2 = 0 := by omega
      have hs : (b - a) % 2 = 1 := by omega
      exact ⟨2, by simp [iterate, step, ha, hbe, hs]; omega⟩
  · have hb : b % 2 = 1 := (has_odd hp).resolve_left ha
    have hae : a % 2 = 0 := by omega
    exact ⟨1, by simp [iterate, step, hae, hb]; omega⟩

theorem reach_terminal {p : State} (hp : primitive p) :
    ∃ n, terminal (iterate n p) := by
  obtain ⟨a, b⟩ := p
  obtain ⟨m, hm⟩ := enters_odd hp
  let q := iterate m (a, b)
  obtain ⟨n, hn⟩ := reach_terminal_odd q.1 q.2 hm.1 hm.2 (primitive_iterate hp m)
  exact ⟨m + n, by simpa [iterate_add] using hn⟩

def character (w : Int) : Int :=
  let r := w % 7
  if r = 0 then 0 else if r = 1 ∨ r = 2 ∨ r = 4 then 1 else -1

/-- The quadratic character of the linear form, with its parity correction. -/
def invariant (p : State) : Int :=
  let value := character (p.1 + 2 * p.2)
  if p.1 % 2 = 0 ∧ p.2 % 2 = 1 then -value else value

private theorem character_sub (a b : Int) :
    character (3 * b - 2 * a) = - character (a + 2 * b) := by
  let r := (a + 2 * b) % 7
  have hr : (3 * b - 2 * a) % 7 = (-2 * r) % 7 := by dsimp [r]; omega
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by
    dsimp [r]; omega
  unfold character
  dsimp only
  rw [hr, ← show r = (a + 2 * b) % 7 from rfl]
  rcases hcases with h | h | h | h | h | h | h <;> rw [h] <;> decide

theorem invariant_step {p : State} (hp : primitive p) :
    invariant (step p) = invariant p := by
  obtain ⟨a, b⟩ := p
  have hd : a % 2 = 1 ∨ b % 2 = 1 := has_odd hp
  by_cases h : a % 2 = b % 2
  · have ha : a % 2 = 1 := by omega
    have hb : b % 2 = 1 := by omega
    have hsum : b + 2 * ((a + b) / 2) = a + 2 * b := by omega
    simp [step, invariant, h, ha, hb, hsum]
  · have hsum : b + 2 * (b - a) = 3 * b - 2 * a := by omega
    rcases hd with ha | hb
    · have hb : b % 2 = 0 := by omega
      have hs : (b - a) % 2 = 1 := by omega
      simp [step, invariant, h, ha, hb, hs, hsum, character_sub]
    · have ha : a % 2 = 0 := by omega
      simp [step, invariant, h, ha, hb, hsum, character_sub]

theorem invariant_iterate {p : State} (hp : primitive p) (n : Nat) :
    invariant (iterate n p) = invariant p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    exact (ih (primitive_step hp)).trans (invariant_step hp)

theorem cycle_certificate :
    step (1, 1) = (1, 1) ∧ step (-1, -1) = (-1, -1) ∧
    step (1, 3) = (3, 2) ∧ step (3, 2) = (2, -1) ∧
    step (2, -1) = (-1, -3) ∧ step (-1, -3) = (-3, -2) ∧
    step (-3, -2) = (-2, 1) ∧ step (-2, 1) = (1, 3) := by decide

def target (j : Int) : State :=
  if j = -1 then (1, 1) else if j = 1 then (-1, -1) else (1, 3)

theorem classify_primitive {p : State} (hp : primitive p) :
    ∃ n, iterate n p = target (invariant p) := by
  obtain ⟨n, hn⟩ := reach_terminal hp
  have hj := invariant_iterate hp n
  rcases hn with hn | hn | hn | hn
  · have h : invariant p = -1 := by rw [hn] at hj; exact hj.symm
    exact ⟨n, by simpa [target, h] using hn⟩
  · have h : invariant p = 1 := by rw [hn] at hj; exact hj.symm
    exact ⟨n, by simpa [target, h] using hn⟩
  · have h : invariant p = 0 := by rw [hn] at hj; exact hj.symm
    exact ⟨n, by simpa [target, h] using hn⟩
  · have h : invariant p = 0 := by rw [hn] at hj; exact hj.symm
    exact ⟨n + 3, by rw [iterate_add, hn]; simpa [target, h] using
      (show iterate 3 (-1, -3) = (1, 3) by decide)⟩

def seedTarget (x : Int) : State :=
  let r := x % 7
  if r = 1 ∨ r = 2 ∨ r = 6 then (1, 1)
  else if r = 3 then (1, 3)
  else (-1, -1)

private theorem primitive_seed (x : Int) : primitive (1, x) :=
  fun _ h _ => h

private theorem seed_target (x : Int) : target (invariant (1, x)) = seedTarget x := by
  let r := x % 7
  have hr : (1 + 2 * x) % 7 = (1 + 2 * r) % 7 := by dsimp [r]; omega
  have hcases : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 := by
    dsimp [r]; omega
  have hsign : ¬ ((1 : Int) % 2 = 0 ∧ x % 2 = 1) := by omega
  simp only [invariant, target, seedTarget, character, Prod.fst, Prod.snd, hsign, if_false]
  rw [hr, ← show r = x % 7 from rfl]
  rcases hcases with h | h | h | h | h | h | h <;> rw [h] <;> decide

/-- Every integer seed reaches the orbit predicted by its residue modulo seven. -/
theorem seed_classification (x : Int) : ∃ n, iterate n (1, x) = seedTarget x := by
  simpa only [seed_target] using classify_primitive (primitive_seed x)

/-- An exact membership criterion for the sequence defined in OEIS A072893. -/
theorem reaches_one_iff (x : Int) :
    (∃ n, iterate n (1, x) = (1, 1)) ↔ x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6 := by
  constructor
  · rintro ⟨n, hn⟩
    have hj := invariant_iterate (primitive_seed x) n
    rw [hn] at hj
    have htarget : seedTarget x = (1, 1) := by
      rw [← seed_target, ← hj]
      decide
    unfold seedTarget at htarget
    dsimp only at htarget
    split at htarget
    · assumption
    · split at htarget <;> simp_all
  · intro hx
    obtain ⟨n, hn⟩ := seed_classification x
    exact ⟨n, by simpa [seedTarget, hx] using hn⟩

private theorem one_fixed (n : Nat) : iterate n (1, 1) = (1, 1) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [iterate, cycle_certificate.1] using ih

/-- The criterion in terms of eventual constancy of the scalar recurrence. -/
theorem eventually_one_iff (x : Int) :
    (∃ N, ∀ n ≥ N, (iterate n (1, x)).1 = 1) ↔
    x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6 := by
  rw [← reaches_one_iff]
  constructor
  · rintro ⟨N, h⟩
    refine ⟨N, Prod.ext (h N (Nat.le_refl N)) ?_⟩
    have hnext := h (N + 1) (by omega)
    rw [iterate_add] at hnext
    rcases hs : iterate N (1, x) with ⟨a, b⟩
    simpa [hs, iterate, step] using hnext
  · rintro ⟨N, h⟩
    refine ⟨N, fun n hn => ?_⟩
    rw [show n = N + (n - N) by omega, iterate_add, h, one_fixed]

/-- The positive seeds reaching one, in increasing order and zero-based. -/
def enumeratedSeed (n : Nat) : Nat :=
  7 * (n / 3) + if n % 3 = 0 then 1 else if n % 3 = 1 then 2 else 6

theorem enumeration_increases {m n : Nat} (hmn : m < n) :
    enumeratedSeed m < enumeratedSeed n := by
  unfold enumeratedSeed
  repeat' split
  all_goals omega

theorem enumeration_exact (x : Nat) :
    (∃ n, enumeratedSeed n = x) ↔
    x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 6 := by
  constructor
  · rintro ⟨n, rfl⟩
    unfold enumeratedSeed
    repeat' split
    all_goals omega
  · rintro (hx | hx | hx)
    · refine ⟨3 * (x / 7), ?_⟩
      unfold enumeratedSeed
      repeat' split
      all_goals omega
    · refine ⟨3 * (x / 7) + 1, ?_⟩
      unfold enumeratedSeed
      repeat' split
      all_goals omega
    · refine ⟨3 * (x / 7) + 2, ?_⟩
      unfold enumeratedSeed
      repeat' split
      all_goals omega

theorem gap_formula (n : Nat) :
    enumeratedSeed (n + 1) - enumeratedSeed n =
      if n % 3 = 0 then 1 else if n % 3 = 1 then 4 else 2 := by
  unfold enumeratedSeed
  repeat' split
  all_goals omega

/-- A uniform integer error bound implying the one-based ratio limit 7/3. -/
theorem enumeration_error (n : Nat) :
    3 * enumeratedSeed n + 3 ≤ 7 * (n + 1) ∧
    7 * (n + 1) ≤ 3 * enumeratedSeed n + 8 := by
  unfold enumeratedSeed
  repeat' split
  all_goals omega

#print axioms classify_primitive
#print axioms seed_classification
#print axioms eventually_one_iff
#print axioms enumeration_exact
#print axioms gap_formula
#print axioms enumeration_error

end A072893
