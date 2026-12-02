import Std

/-!
# Exact side counts for the regular star arrangement proof

All arguments in this file use integer angular coordinates and Lean's standard
library. The surrounding Euclidean interpretation is described in the paper.
-/

namespace StarRegions

set_option autoImplicit false

private theorem count_band (n a b : Nat) (hab : a ≤ b) :
    (List.range n).countP (fun x => decide (a ≤ x ∧ x < b)) =
      min n b - min n a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, List.countP_singleton, ih]
    split
    · rename_i h
      simp at h
      omega
    · rename_i h
      simp at h
      omega

private theorem count_disjoint_or {α : Type} (xs : List α) (p q : α → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ xs, ¬ (p x ∧ q x)) :
    xs.countP (fun x => decide (p x ∨ q x)) =
      xs.countP (fun x => decide (p x)) + xs.countP (fun x => decide (q x)) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hd := h x (List.mem_cons_self ..)
    have htail : ∀ y ∈ xs, ¬ (p y ∧ q y) := fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.countP_cons, ih htail, decide_eq_true_eq]
    by_cases hp : p x <;> by_cases hq : q x <;> simp_all <;> omega

/-- The number of side indices whose endpoints lie on opposite sides of a
line cutting off a contiguous block of `t` vertices, with `t + k ≤ m`. -/
theorem cyclic_cut_count (m k t : Nat) (hm : 0 < m) (htk : t + k ≤ m) :
    (List.range m).countP (fun x => decide ((x < t ∧ t ≤ (x + k) % m) ∨
      (t ≤ x ∧ (x + k) % m < t))) = 2 * min t k := by
  have hcut :
      (List.range m).countP (fun x => decide ((x < t ∧ t ≤ (x + k) % m) ∨
        (t ≤ x ∧ (x + k) % m < t))) =
      (List.range m).countP (fun x => decide ((t - k ≤ x ∧ x < t) ∨
        (m - k ≤ x ∧ x < m - k + min t k))) := by
    apply List.countP_congr
    intro x hx
    have hxm := List.mem_range.mp hx
    simp only [decide_eq_true_eq]
    by_cases hwrap : m ≤ x + k
    · have hmod : (x + k) % m = x + k - m := by
        rw [Nat.mod_eq_sub_mod hwrap, Nat.mod_eq_of_lt]
        omega
      rw [hmod]
      omega
    · rw [Nat.mod_eq_of_lt (by omega)]
      omega
  rw [hcut, count_disjoint_or]
  · rw [count_band m (t - k) t (by omega),
      count_band m (m - k) (m - k + min t k) (by omega)]
    omega
  · intro x _
    omega

/-- Points of a shifted uniform grid in an open central arc. One turn is
`spacing * d` ticks and the arc has radius `spacing * h`. -/
theorem shifted_grid_count (d h spacing offset : Nat) (hoff : 0 < offset)
    (hlt : offset < spacing) (hsize : 2 * h ≤ d) :
    (List.range d).countP (fun x => decide
      (min (spacing * x + offset) (spacing * d - (spacing * x + offset)) <
        spacing * h)) = 2 * h := by
  by_cases hz : h = 0
  · subst h
    simp
  have hsets :
      (List.range d).countP (fun x => decide
        (min (spacing * x + offset) (spacing * d - (spacing * x + offset)) <
          spacing * h)) =
      (List.range d).countP (fun x => decide ((0 ≤ x ∧ x < h) ∨
        (d - h ≤ x ∧ x < d))) := by
    apply List.countP_congr
    intro x hx
    have hxd := List.mem_range.mp hx
    simp only [decide_eq_true_eq]
    have hleft : spacing * x + offset < spacing * h ↔ x < h := by
      constructor
      · intro hx
        by_cases hxh : x < h
        · exact hxh
        · have hmul := Nat.mul_le_mul_left spacing (show h ≤ x by omega)
          omega
      · intro hx
        have hmul := Nat.mul_le_mul_left spacing (show x + 1 ≤ h by omega)
        rw [Nat.mul_succ] at hmul
        omega
    have hright : spacing * d - (spacing * x + offset) < spacing * h ↔
        d - h ≤ x := by
      constructor
      · intro hx
        by_cases hdx : d - h ≤ x
        · exact hdx
        · have hmul := Nat.mul_le_mul_left spacing (show x + 1 + h ≤ d by omega)
          rw [Nat.mul_add, Nat.mul_succ] at hmul
          omega
      · intro hx
        have hmul := Nat.mul_le_mul_left spacing (show d ≤ x + h by omega)
        rw [Nat.mul_add] at hmul
        have hpos : 0 < spacing * h := Nat.mul_pos (by omega) (by omega)
        omega
    omega
  rw [hsets, count_disjoint_or]
  · rw [count_band d 0 h (by omega), count_band d (d - h) d (by omega)]
    omega
  · intro x _
    omega


private theorem range_shift_perm (d q : Nat) :
    ((List.range d).map (fun x => (x + q) % d)).Perm (List.range d) := by
  have one : ((List.range d).map (fun x => (x + 1) % d)).Perm (List.range d) := by
    cases d with
    | zero => simp
    | succ d =>
      have hm : (List.range d).map (fun x => (x + 1) % (d + 1)) =
          (List.range d).map Nat.succ := by
        apply List.map_congr_left
        intro x hx
        exact Nat.mod_eq_of_lt (by have := List.mem_range.mp hx; omega)
      have hs : ((List.range (d + 1)).map (fun x => (x + 1) % (d + 1))) =
          (List.range d).map Nat.succ ++ [0] := by
        rw [List.range_succ, List.map_append, hm, List.map_singleton, Nat.mod_self]
      rw [hs, List.range_succ_eq_map]
      exact List.perm_append_comm
  induction q with
  | zero =>
    have hm : (List.range d).map (fun x => (x + 0) % d) = (List.range d).map id := by
      apply List.map_congr_left
      intro x hx
      exact Nat.mod_eq_of_lt (List.mem_range.mp hx)
    rw [hm]
    simp
  | succ q ih =>
    have hp := (ih.map (fun x => (x + 1) % d)).trans one
    simpa only [List.map_map, Function.comp_def, Nat.mod_add_mod, Nat.add_assoc] using hp

/-- The same open-arc count when the grid phase is specified in absolute ticks,
allowing wrap at the end of the turn. Nonalignment means that the phase is
not a multiple of one spacing. -/
theorem circular_grid_count (d h spacing phase : Nat) (hspacing : 0 < spacing)
    (hphase : phase % spacing ≠ 0) (hsize : 2 * h ≤ d) :
    (List.range d).countP (fun x =>
      let r := (spacing * x + phase) % (spacing * d)
      decide (min r (spacing * d - r) < spacing * h)) = 2 * h := by
  let offset := phase % spacing
  let q := phase / spacing
  have hmod (x : Nat) :
      (spacing * x + phase) % (spacing * d) = spacing * ((x + q) % d) + offset := by
    rw [Nat.mod_mul, Nat.mul_add_mod_self_left, Nat.mul_add_div hspacing, Nat.add_comm offset]
  simp only [hmod]
  let hit (x : Nat) := decide
    (min (spacing * x + offset) (spacing * d - (spacing * x + offset)) < spacing * h)
  change (List.range d).countP (fun x => hit ((x + q) % d)) = _
  calc
    _ = ((List.range d).map (fun x => (x + q) % d)).countP hit := by
      rw [List.countP_map]
      rfl
    _ = (List.range d).countP hit := (range_shift_perm d q).countP_eq hit
    _ = 2 * h := shifted_grid_count d h spacing offset (by omega) (Nat.mod_lt _ hspacing) hsize


/-- The shorter angular distance between two normals, in integer ticks. -/
def angleDistance (period a b : Nat) : Nat :=
  let r := (period + a - b) % period
  min r (period - r)

theorem angleDistance_comm {period a b : Nat} (ha : a < period) (hb : b < period) :
    angleDistance period a b = angleDistance period b a := by
  unfold angleDistance
  by_cases hab : a = b
  · rw [hab]
  by_cases hlt : a < b
  · have hr : (period + a - b) % period = period + a - b :=
      Nat.mod_eq_of_lt (by omega)
    have hs : (period + b - a) % period = b - a := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have h : period + b - a - period = b - a := by omega
      rw [h, Nat.mod_eq_of_lt (by omega)]
    rw [hr, hs]
    dsimp only
    omega
  · have hr : (period + a - b) % period = a - b := by
      rw [Nat.mod_eq_sub_mod (by omega)]
      have h : period + a - b - period = a - b := by omega
      rw [h, Nat.mod_eq_of_lt (by omega)]
    have hs : (period + b - a) % period = period + b - a :=
      Nat.mod_eq_of_lt (by omega)
    rw [hr, hs]
    dsimp only
    omega

private theorem normal_lt_period {period d spacing unit phase i : Nat}
    (hperiod : spacing * d = period) (hphase : phase < unit) (hunit : unit ∣ spacing)
    (hspacing : 0 < spacing) (hi : i < d) :
    phase + spacing * i < period := by
  have hu := Nat.le_of_dvd hspacing hunit
  have hm := Nat.mul_le_mul_left spacing (show i + 1 ≤ d by omega)
  rw [Nat.mul_succ, hperiod] at hm
  omega

private theorem nonaligned_phase {period spacing unit a b : Nat}
    (hperiod : unit ∣ period) (hspacing : unit ∣ spacing) (ha : a < unit)
    (hb : b < period) (hneq : a ≠ b % unit) :
    (period + a - b) % spacing ≠ 0 := by
  intro hz
  have hd := Nat.dvd_trans hspacing (Nat.dvd_iff_mod_eq_zero.mpr hz)
  have hr := congrArg (fun x => x % unit)
    (show period + a - b + b = period + a by omega)
  have hi : (period + a - b + b) % unit = b % unit := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod]
  have hj : (period + a) % unit = a := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hperiod, Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt ha]
  change (period + a - b + b) % unit = (period + a) % unit at hr
  rw [hi, hj] at hr
  exact hneq hr.symm

private theorem normals_inside_arc {period d spacing unit phase other h : Nat}
    (hperiod : spacing * d = period) (hspacing : 0 < spacing)
    (hunit : unit ∣ spacing) (hphase : phase < unit) (hother : other < period)
    (hnon : phase ≠ other % unit) (hsize : 2 * h ≤ d) :
    (List.range d).countP (fun i =>
      decide (angleDistance period (phase + spacing * i) other < spacing * h)) = 2 * h := by
  have hunitPeriod : unit ∣ period := hperiod ▸ Nat.dvd_mul_right_of_dvd hunit d
  have hnonalign := nonaligned_phase hunitPeriod hunit hphase hother hnon
  calc
    _ = (List.range d).countP (fun i =>
      let r := (spacing * i + (period + phase - other)) % (spacing * d)
      decide (min r (spacing * d - r) < spacing * h)) := by
        apply List.countP_congr
        intro i _
        have heq : period + (phase + spacing * i) - other =
            spacing * i + (period + phase - other) := by omega
        simp only [angleDistance, hperiod, heq]
    _ = 2 * h := circular_grid_count d h spacing (period + phase - other) hspacing
      hnonalign hsize

private theorem sum_map_const {α : Type} (xs : List α) (n : Nat) :
    (xs.map (fun _ => n)).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.succ_mul, Nat.add_comm]

private theorem sum_map_add {α : Type} (xs : List α) (f g : α → Nat) :
    (xs.map (fun x => f x + g x)).sum = (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [ih, Nat.add_assoc, Nat.add_left_comm]

private theorem countP_as_sum {α : Type} (xs : List α) (p : α → Bool) :
    (xs.map (fun x => if p x then 1 else 0)).sum = xs.countP p := by
  induction xs with
  | nil => simp
  | cons _ _ ih => simp [List.countP_cons, ih, Nat.add_comm]

private theorem sum_countP_swap {α β : Type} (xs : List α) (ys : List β)
    (p : α → β → Bool) :
    (xs.map (fun x => ys.countP (p x))).sum =
      (ys.map (fun y => xs.countP (fun x => p x y))).sum := by
  induction xs with
  | nil => simp [sum_map_const]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, List.countP_cons, sum_map_add]
    rw [countP_as_sum, Nat.add_comm]

private theorem shorter_iff {period m n s t k l : Nat} (hpos : 0 < period)
    (hm : s * m = period) (hn : t * n = period) :
    s * k ≤ t * l ↔ n * k ≤ m * l := by
  have h₁ : (s * k) * (m * n) = period * (n * k) := by
    rw [← hm]
    ac_rfl
  have h₂ : (t * l) * (m * n) = period * (m * l) := by
    rw [← hn]
    ac_rfl
  constructor
  · intro h
    have hh := Nat.mul_le_mul_right (m * n) h
    rw [h₁, h₂] at hh
    exact Nat.le_of_mul_le_mul_left hh hpos
  · intro h
    have hh := Nat.mul_le_mul_left period h
    rw [← h₁, ← h₂] at hh
    have hmn : 0 < m * n := Nat.mul_pos (by by_cases hz : m = 0 <;> simp_all <;> omega) (by
      by_cases hz : n = 0 <;> simp_all <;> omega)
    exact Nat.le_of_mul_le_mul_right hh hmn

/-- Count pairs of normals within both angular thresholds. -/
def gridPairCount (period m n k l s t a b : Nat) : Nat :=
  ((List.range m).map (fun i => (List.range n).countP (fun j => decide
    (angleDistance period (a + s * i) (b + t * j) < min (s * k) (t * l))))).sum

/-- Count pairs of distinct, nonaligned angular grids whose normals are
closer than both side thresholds. For a common turn of length `period`,
the normal spacings are `s` and `t`; the phase difference is nonzero
modulo a common divisor of the spacings. -/
theorem pair_angular_count {period m n k l s t unit a b : Nat}
    (hperiod : 0 < period) (hms : s * m = period) (hnt : t * n = period)
    (hs : 0 < s) (ht : 0 < t) (hus : unit ∣ s) (hut : unit ∣ t)
    (ha : a < unit) (hb : b < unit) (hab : a ≠ b)
    (hk : 2 * k ≤ m) (hl : 2 * l ≤ n) :
    gridPairCount period m n k l s t a b = 2 * min (m * l) (n * k) := by
  unfold gridPairCount
  have hna (i : Nat) (hi : i < m) : a + s * i < period :=
    normal_lt_period hms ha hus hs hi
  have hnb (j : Nat) (hj : j < n) : b + t * j < period :=
    normal_lt_period hnt hb hut ht hj
  have hra (i : Nat) : (a + s * i) % unit = a := by
    have hd : unit ∣ s * i := Nat.dvd_mul_right_of_dvd hus i
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt ha]
  have hrb (j : Nat) : (b + t * j) % unit = b := by
    have hd : unit ∣ t * j := Nat.dvd_mul_right_of_dvd hut j
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.add_zero, Nat.mod_mod,
      Nat.mod_eq_of_lt hb]
  by_cases hsmall : s * k ≤ t * l
  · rw [Nat.min_eq_left hsmall, Nat.min_eq_right ((shorter_iff hperiod hms hnt).mp hsmall)]
    rw [sum_countP_swap]
    have hcol : ((List.range n).map (fun j => (List.range m).countP (fun i => decide
        (angleDistance period (a + s * i) (b + t * j) < s * k)))) =
        (List.range n).map (fun _ => 2 * k) := by
      apply List.map_congr_left
      intro j hj
      exact normals_inside_arc hms hs hus ha (hnb j (List.mem_range.mp hj))
        (by rwa [hrb]) hk
    rw [hcol, sum_map_const, List.length_range]
    ac_rfl
  · have hsmall' : t * l ≤ s * k := by omega
    rw [Nat.min_eq_right hsmall', Nat.min_eq_left ((shorter_iff hperiod hnt hms).mp hsmall')]
    have hrow : ((List.range m).map (fun i => (List.range n).countP (fun j => decide
        (angleDistance period (a + s * i) (b + t * j) < t * l)))) =
        (List.range m).map (fun _ => 2 * l) := by
      apply List.map_congr_left
      intro i hi
      have hi' := hna i (List.mem_range.mp hi)
      calc
        _ = (List.range n).countP (fun j => decide
            (angleDistance period (b + t * j) (a + s * i) < t * l)) := by
          apply List.countP_congr
          intro j hj
          rw [angleDistance_comm hi' (hnb j (List.mem_range.mp hj))]
        _ = 2 * l := normals_inside_arc hnt ht hut hb hi' (by rw [hra]; exact Ne.symm hab) hl
    rw [hrow, sum_map_const, List.length_range]
    ac_rfl


/-- Use the forward angular difference to count each self-crossing once.
The admissibility condition makes the forward arc shorter than half a turn. -/
def gridSelfCount (m k : Nat) : Nat :=
  ((List.range m).map (fun i => (List.range m).countP (fun j =>
    let d := (m + j - i) % m
    decide (0 < d ∧ d < k)))).sum

theorem self_angular_count (m k : Nat) (hk : k ≤ m) :
    gridSelfCount m k = m * (k - 1) := by
  unfold gridSelfCount
  have hrow : ((List.range m).map (fun i => (List.range m).countP (fun j =>
      let d := (m + j - i) % m
      decide (0 < d ∧ d < k)))) = (List.range m).map (fun _ => k - 1) := by
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.mp hi
    let hit := fun j => decide (1 ≤ j ∧ j < k)
    have hswap (j : Nat) : m + j - i = j + (m - i) := by omega
    calc
      _ = ((List.range m).map (fun j => (j + (m - i)) % m)).countP hit := by
        rw [List.countP_map]
        apply List.countP_congr
        intro j _
        simp only [hswap, Function.comp_def, hit, decide_eq_true_eq]
        omega
      _ = (List.range m).countP hit := (range_shift_perm m (m - i)).countP_eq hit
      _ = k - 1 := by
        by_cases hk0 : k = 0
        · subst k
          simp [hit]
        · dsimp [hit]
          rw [count_band m 1 k (by omega)]
          omega
  rw [hrow, sum_map_const, List.length_range]

/-- A step-`step` regular figure with `sides` vertices on its circumcircle. -/
structure StarType where
  sides : Nat
  step : Nat
  step_pos : 0 < step
  step_lt_half : 2 * step < sides

theorem StarType.sides_pos (t : StarType) : 0 < t.sides := by
  have := t.step_lt_half
  omega

/-- Least common multiple of all the numbers of sides in the collection. -/
def familyGrid (types : List StarType) : Nat :=
  types.foldr (fun t d => t.sides.lcm d) 1

private theorem familyGrid_pos (types : List StarType) : 0 < familyGrid types := by
  induction types with
  | nil => decide
  | cons t ts ih => exact Nat.lcm_pos t.sides_pos ih

private theorem dvd_familyGrid (types : List StarType) (t : StarType) (ht : t ∈ types) :
    t.sides ∣ familyGrid types := by
  induction types with
  | nil => simp at ht
  | cons u ts ih =>
    change t.sides ∣ u.sides.lcm (familyGrid ts)
    rcases List.mem_cons.mp ht with h | h
    · subst u
      exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_lcm_right _ _)

/-- A full turn in the simultaneous placement. Figure `i` has phase `i` ticks. -/
def familyPeriod (types : List StarType) : Nat :=
  types.length * familyGrid types

/-- Successive normals of figure `i` are separated by this many ticks. -/
def familySpacing (types : List StarType) (i : Fin types.length) : Nat :=
  types.length * (familyGrid types / (types.get i).sides)

theorem family_spacing_mul_period (types : List StarType) (i : Fin types.length) :
    familySpacing types i * (types.get i).sides = familyPeriod types := by
  have hd := dvd_familyGrid types (types.get i) (List.get_mem types i)
  simp only [familySpacing, familyPeriod, Nat.mul_assoc, Nat.div_mul_cancel hd]

theorem family_period_pos (types : List StarType) (i : Fin types.length) :
    0 < familyPeriod types :=
  Nat.mul_pos (by have := i.isLt; omega) (familyGrid_pos types)

theorem family_spacing_pos (types : List StarType) (i : Fin types.length) :
    0 < familySpacing types i := by
  have h := family_spacing_mul_period types i
  have hp := family_period_pos types i
  by_cases hz : familySpacing types i = 0
  · simp [hz] at h
    omega
  · omega

theorem family_side_tick_lt (types : List StarType) (i : Fin types.length)
    (j : Fin (types.get i).sides) :
    i.val + familySpacing types i * j.val < familyPeriod types :=
  normal_lt_period (family_spacing_mul_period types i) i.isLt ⟨_, rfl⟩
    (family_spacing_pos types i) j.isLt

/-- The angular grid used for the explicit placement attains every mixed pair
bound simultaneously, for any list of figure types. -/
theorem family_pair_angular_count (types : List StarType)
    (i j : Fin types.length) (hij : i ≠ j) :
    gridPairCount (familyPeriod types) (types.get i).sides (types.get j).sides
      (types.get i).step (types.get j).step (familySpacing types i)
      (familySpacing types j) i.val j.val =
      2 * min ((types.get i).sides * (types.get j).step)
        ((types.get j).sides * (types.get i).step) := by
  exact pair_angular_count (family_period_pos types i) (family_spacing_mul_period types i)
    (family_spacing_mul_period types j) (family_spacing_pos types i)
    (family_spacing_pos types j) ⟨_, rfl⟩ ⟨_, rfl⟩ i.isLt j.isLt
    (fun h => hij (Fin.ext h)) (Nat.le_of_lt (types.get i).step_lt_half)
    (Nat.le_of_lt (types.get j).step_lt_half)

private theorem angleDistance_not_dvd {period unit a b : Nat}
    (hp : 0 < period) (hu : unit ∣ period) (hb : b < period)
    (hab : a % unit ≠ b % unit) : ¬ unit ∣ angleDistance period a b := by
  let raw := period + a - b
  let r := raw % period
  have hr : r < period := Nat.mod_lt _ hp
  have hmod : r % unit = raw % unit := by
    obtain ⟨q, hq⟩ := hu
    change raw % period % unit = _
    rw [hq, Nat.mod_mul_right_mod]
  have hraw : ¬ unit ∣ raw := by
    intro hd
    have hsum : raw + b = period + a := by dsimp [raw]; omega
    have he := congrArg (fun x => x % unit) hsum
    have h₁ : (raw + b) % unit = b % unit := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, Nat.zero_add, Nat.mod_mod]
    have h₂ : (period + a) % unit = a % unit := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hu, Nat.zero_add, Nat.mod_mod]
    change (raw + b) % unit = (period + a) % unit at he
    rw [h₁, h₂] at he
    exact hab he.symm
  have hrnot : ¬ unit ∣ r := by
    intro h
    apply hraw
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [← hmod, Nat.mod_eq_zero_of_dvd h]
  have hcomp : ¬ unit ∣ period - r := by
    intro h
    have hd := Nat.dvd_sub hu h
    have he : period - (period - r) = r := by omega
    exact hrnot (he ▸ hd)
  change ¬ unit ∣ min r (period - r)
  by_cases h : r ≤ period - r
  · simpa only [Nat.min_eq_left h] using hrnot
  · simpa only [Nat.min_eq_right (show period - r ≤ r by omega)] using hcomp

/-- No pair of normals from distinct figures in the explicit placement has
zero angular separation or separation equal to either figure's endpoint
threshold. This checks both exclusions in the paper's integer grid. -/
theorem family_normals_avoid_alignment (types : List StarType)
    (i j : Fin types.length) (hij : i ≠ j)
    (a : Fin (types.get i).sides) (b : Fin (types.get j).sides) :
    let distance := angleDistance (familyPeriod types) (i.val + familySpacing types i * a.val)
      (j.val + familySpacing types j * b.val)
    distance ≠ 0 ∧ distance ≠ familySpacing types i * (types.get i).step ∧
      distance ≠ familySpacing types j * (types.get j).step := by
  let period := familyPeriod types
  let s := familySpacing types i
  let t := familySpacing types j
  let unit := types.length
  have hp : 0 < period := family_period_pos types i
  have hu : unit ∣ period := ⟨familyGrid types, rfl⟩
  have hsu : unit ∣ s := ⟨_, rfl⟩
  have htu : unit ∣ t := ⟨_, rfl⟩
  have hjb : j.val + t * b.val < period := family_side_tick_lt types j b
  have hr (phase spacing idx : Nat) (hphase : phase < unit) (hdiv : unit ∣ spacing) :
      (phase + spacing * idx) % unit = phase := by
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_right_of_dvd hdiv idx),
      Nat.add_zero, Nat.mod_mod, Nat.mod_eq_of_lt hphase]
  have hneq : (i.val + s * a.val) % unit ≠ (j.val + t * b.val) % unit := by
    rw [hr i.val s a.val i.isLt hsu, hr j.val t b.val j.isLt htu]
    exact fun he => hij (Fin.ext he)
  have hnd := angleDistance_not_dvd hp hu hjb hneq
  dsimp only
  exact ⟨fun he => hnd (he ▸ Nat.dvd_zero unit),
    fun he => hnd (he ▸ Nat.dvd_mul_right_of_dvd hsu (types.get i).step),
    fun he => hnd (he ▸ Nat.dvd_mul_right_of_dvd htu (types.get j).step)⟩

/-- The region-count arithmetic at a connected placement with only simple
crossings, given the plane Euler identity. -/
theorem regions_from_euler_at_simple_crossings (original crossings faces : Nat)
    (heuler : (original + crossings : Int) - (original + 2 * crossings) + faces = 2) :
    faces = 2 + crossings := by omega


/-- Number of cyclic step-`k` pairs with different labels. -/
def cyclicDisagreements (m k : Nat) (label : Nat → Bool) : Nat :=
  (List.range m).countP fun i => label i != label ((i + k) % m)

private theorem countP_or_le {α : Type} (xs : List α) (p q : α → Bool) :
    xs.countP (fun i => p i || q i) ≤ xs.countP p + xs.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.countP_cons]
    cases p x <;> cases q x <;> simp <;> omega

/-- A step of length `k` can disagree only if it passes an adjacent
disagreement. Charging the `k` possible offsets yields the bound. -/
theorem cyclic_disagreements_le (m k : Nat) (label : Nat → Bool) :
    cyclicDisagreements m k label ≤ k * cyclicDisagreements m 1 label := by
  induction k with
  | zero =>
    have hzero : cyclicDisagreements m 0 label = 0 := by
      apply List.countP_eq_zero.mpr
      intro i hi
      rw [Nat.add_zero, Nat.mod_eq_of_lt (List.mem_range.mp hi)]
      simp
    simp [hzero]
  | succ k ih =>
    let next i := (i + k) % m
    let a i := label i != label (next i)
    let b i := label i != label ((i + 1) % m)
    have hnext : (List.range m).countP (fun i => b (next i)) = cyclicDisagreements m 1 label := by
      have h := (range_shift_perm m k).countP_eq b
      change _ = (List.range m).countP b
      simpa only [List.countP_map, Function.comp_def] using h
    have hsplit : cyclicDisagreements m (k + 1) label ≤
        (List.range m).countP (fun i => a i || b (next i)) := by
      apply List.countP_mono_left
      intro i _ hi
      change (label i != label ((i + (k + 1)) % m)) = true at hi
      change ((label i != label (next i)) ||
        (label (next i) != label ((next i + 1) % m))) = true
      have hidx : (next i + 1) % m = (i + (k + 1)) % m := by
        simpa only [next, Nat.add_assoc] using Nat.mod_add_mod (i + k) m 1
      rw [hidx]
      have hBool (x y z : Bool) : (x != z) = true → ((x != y) || (y != z)) = true := by
        cases x <;> cases y <;> cases z <;> decide
      exact hBool _ _ _ hi
    have hsum := Nat.le_trans hsplit (countP_or_le (List.range m) a (fun i => b (next i)))
    change cyclicDisagreements m (k + 1) label ≤
      cyclicDisagreements m k label + (List.range m).countP (fun i => b (next i)) at hsum
    rw [hnext] at hsum
    rw [Nat.succ_mul]
    exact Nat.le_trans hsum (Nat.add_le_add_right ih _)

/-- The signs of the vertices relative to the intersecting line. -/
inductive LineSide where
  | negative | onLine | positive
  deriving DecidableEq

def shiftedSide (onPositive : Bool) : LineSide → Bool
  | .negative => false
  | .onLine => onPositive
  | .positive => true

private def indicator (flag : Bool) : Nat := if flag then 1 else 0

/-- Side-index accounting for the two parallel translates of a degenerate
cut. An edge with two zero endpoints is an edge contained in the line and
reduces the number of separate vertex contacts by one. -/
theorem degenerate_cut_le (m k bound : Nat) (sign : Nat → LineSide)
    (hpos : (List.range m).countP (fun i => shiftedSide true (sign i) !=
      shiftedSide true (sign ((i + k) % m))) ≤ bound)
    (hneg : (List.range m).countP (fun i => shiftedSide false (sign i) !=
      shiftedSide false (sign ((i + k) % m))) ≤ bound) :
    (List.range m).countP (fun i => decide (sign i ≠ .onLine ∧
      sign ((i + k) % m) ≠ .onLine ∧ sign i ≠ sign ((i + k) % m))) +
    (List.range m).countP (fun i => decide (sign i = .onLine)) -
    (List.range m).countP (fun i => decide (sign i = .onLine ∧
      sign ((i + k) % m) = .onLine)) ≤ bound := by
  let xs := List.range m
  let shift (i : Nat) := (i + k) % m
  let plus i := shiftedSide true (sign i) != shiftedSide true (sign (shift i))
  let minus i := shiftedSide false (sign i) != shiftedSide false (sign (shift i))
  let cross i := decide (sign i ≠ .onLine ∧ sign (shift i) ≠ .onLine ∧
    sign i ≠ sign (shift i))
  let on i := decide (sign i = .onLine)
  let overlap i := decide (sign i = .onLine ∧ sign (shift i) = .onLine)
  have hedge (i : Nat) :
      indicator (plus i) + indicator (minus i) + (indicator (overlap i) + indicator (overlap i)) =
      indicator (cross i) + indicator (cross i) + (indicator (on i) + indicator (on (shift i))) := by
    dsimp [plus, minus, cross, on, overlap, shift]
    cases hx : sign i <;> cases hy : sign ((i + k) % m) <;> decide
  have hsum :
      ((xs.map (fun i => indicator (plus i) + indicator (minus i) +
        (indicator (overlap i) + indicator (overlap i)))).sum) =
      ((xs.map (fun i => indicator (cross i) + indicator (cross i) +
        (indicator (on i) + indicator (on (shift i))))).sum) := by
    simp only [hedge]
  have hshift : xs.countP (fun i => on (shift i)) = xs.countP on := by
    have hperm := (range_shift_perm m k).countP_eq on
    simpa only [List.countP_map, Function.comp_def] using hperm
  simp only [sum_map_add, indicator, countP_as_sum, hshift] at hsum
  change xs.countP plus ≤ bound at hpos
  change xs.countP minus ≤ bound at hneg
  change xs.countP cross + xs.countP on - xs.countP overlap ≤ bound
  omega

/-- Each unordered pair of distinct figure indices appears in increasing order. -/
def indexPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i =>
    ((List.range n).filter (fun j => decide (i < j))).map (fun j => (i, j))

theorem mem_indexPairs {n i j : Nat} : (i, j) ∈ indexPairs n ↔ i < j ∧ j < n := by
  simp only [indexPairs, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨i', _, j', ⟨hj, hij⟩, rfl, rfl⟩
    exact ⟨hij, hj⟩
  · rintro ⟨hij, hj⟩
    exact ⟨i, by omega, j, ⟨hj, hij⟩, rfl, rfl⟩

private theorem sum_map_mono {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    have htail := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simpa only [List.map_cons, List.sum_cons] using Nat.add_le_add hx htail

/-- At least `c - 1` units of pair budget remain unused in a union with
`c` components. Index 0 represents its component, and each other
component contributes a missing pair with index 0. -/
theorem sum_pair_budget {n c : Nat} (hn : 0 < n) (component : Nat → Nat)
    (hcomponent : ∀ i < n, component i < c)
    (hsurj : ∀ j < c, ∃ i < n, component i = j)
    (actual bound : Nat × Nat → Nat)
    (hle : ∀ p ∈ indexPairs n, actual p ≤ bound p)
    (hpos : ∀ p ∈ indexPairs n, 1 ≤ bound p)
    (hzero : ∀ p ∈ indexPairs n, component p.1 ≠ component p.2 → actual p = 0) :
    ((indexPairs n).map actual).sum + (c - 1) ≤ ((indexPairs n).map bound).sum := by
  let rep (j : Nat) := if h : j < c then Classical.choose (hsurj j h) else 0
  have hrep (j : Nat) (hj : j < c) : rep j < n ∧ component (rep j) = j := by
    simpa only [rep, dif_pos hj] using Classical.choose_spec (hsurj j hj)
  let others := (List.range c).erase (component 0)
  let pair := fun j => (0, rep j)
  let missing := others.map pair
  have hothers (j : Nat) (hj : j ∈ others) : j ≠ component 0 ∧ j < c := by
    have h := (List.nodup_range (n := c)).mem_erase_iff.mp hj
    exact ⟨h.1, List.mem_range.mp h.2⟩
  have hmissing_nodup : missing.Nodup := by
    unfold missing List.Nodup
    rw [List.pairwise_map]
    have hd : others.Nodup := (List.nodup_range (n := c)).erase _
    apply hd.imp_of_mem
    intro i j hi hj hne heq
    have hsnd : rep i = rep j := congrArg Prod.snd heq
    have he := congrArg component hsnd
    rw [(hrep i (hothers i hi).2).2, (hrep j (hothers j hj).2).2] at he
    exact hne he
  have hmissing (p : Nat × Nat) (hp : p ∈ missing) : p ∈ indexPairs n ∧ actual p = 0 := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hp
    have ⟨hj0, hjc⟩ := hothers j hj
    have ⟨hjn, hr⟩ := hrep j hjc
    have hposj : 0 < rep j := by
      by_cases he : rep j = 0
      · rw [he] at hr
        exact False.elim (hj0 hr.symm)
      · omega
    have hp' : pair j ∈ indexPairs n := mem_indexPairs.mpr ⟨hposj, hjn⟩
    exact ⟨hp', hzero _ hp' (by change component 0 ≠ component (rep j); rw [hr]; exact Ne.symm hj0)⟩
  let used := fun p : Nat × Nat => decide (p ∈ missing)
  have hcard : c - 1 ≤ (indexPairs n).countP used := by
    rw [List.countP_eq_length_filter]
    have hlen := hmissing_nodup.length_le_of_subset (l₂ := (indexPairs n).filter used) (by
      intro p hp
      exact List.mem_filter.mpr ⟨(hmissing p hp).1, decide_eq_true hp⟩)
    simpa only [missing, List.length_map, others,
      List.length_erase_of_mem (List.mem_range.mpr (hcomponent 0 hn)), List.length_range] using hlen
  have hadd : (((indexPairs n).map actual).sum + (indexPairs n).countP used) ≤
      ((indexPairs n).map bound).sum := by
    rw [← countP_as_sum, ← sum_map_add]
    apply sum_map_mono
    intro p hp
    by_cases hm : p ∈ missing
    · have hz := (hmissing p hm).2
      simpa [used, hm, hz] using hpos p hp
    · simpa [used, hm] using hle p hp
  omega

/-- The upper bound after substituting Euler's planar formula and bounding the
component counts of the successive intersections. -/
theorem region_upper_from_euler {n c regions : Nat} (hn : 0 < n) (component : Nat → Nat)
    (hcomponent : ∀ i < n, component i < c)
    (hsurj : ∀ j < c, ∃ i < n, component i = j)
    (self : Nat → Nat) (actual bound : Nat × Nat → Nat)
    (hle : ∀ p ∈ indexPairs n, actual p ≤ bound p)
    (hpos : ∀ p ∈ indexPairs n, 1 ≤ bound p)
    (hzero : ∀ p ∈ indexPairs n, component p.1 ≠ component p.2 → actual p = 0)
    (heuler : regions ≤ 1 + c + ((List.range n).map self).sum +
      ((indexPairs n).map actual).sum) :
    regions ≤ 2 + ((List.range n).map self).sum + ((indexPairs n).map bound).sum := by
  have := sum_pair_budget hn component hcomponent hsurj actual bound hle hpos hzero
  omega


/-- Predicted self-crossing count of one figure. -/
def selfBudget (t : StarType) : Nat := t.sides * (t.step - 1)

/-- Predicted intersection budget for two figures. -/
def pairBudget (u v : StarType) : Nat :=
  2 * min (u.sides * v.step) (v.sides * u.step)

def selfBudgetAt (types : List StarType) (i : Nat) : Nat :=
  (types[i]?).elim 0 selfBudget

def pairBudgetAt (types : List StarType) (p : Nat × Nat) : Nat :=
  (types[p.1]?).elim 0 (fun u => (types[p.2]?).elim 0 (pairBudget u))

/-- The formula of the paper, including the empty collection. -/
def predictedRegions (types : List StarType) : Nat :=
  if types.isEmpty then 1 else
    2 + ((List.range types.length).map (selfBudgetAt types)).sum +
      ((indexPairs types.length).map (pairBudgetAt types)).sum

private def countedSelfAt (types : List StarType) (i : Nat) : Nat :=
  (types[i]?).elim 0 (fun t => gridSelfCount t.sides t.step)

private def countedPairAt (types : List StarType) (p : Nat × Nat) : Nat :=
  if h₁ : p.1 < types.length then
    if h₂ : p.2 < types.length then
      let i : Fin types.length := ⟨p.1, h₁⟩
      let j : Fin types.length := ⟨p.2, h₂⟩
      gridPairCount (familyPeriod types) (types.get i).sides (types.get j).sides
        (types.get i).step (types.get j).step (familySpacing types i)
        (familySpacing types j) i.val j.val
    else 0
  else 0

/-- The count obtained by enumerating the angles in the explicit placement
and applying the arithmetic of the connected Euler identity. -/
def countedRegions (types : List StarType) : Nat :=
  if types.isEmpty then 1 else
    2 + ((List.range types.length).map (countedSelfAt types)).sum +
      ((indexPairs types.length).map (countedPairAt types)).sum

/-- For every mix of types, the exact angular count yields the closed formula. -/
theorem counted_regions_eq_formula (types : List StarType) :
    countedRegions types = predictedRegions types := by
  have hs : (List.range types.length).map (countedSelfAt types) =
      (List.range types.length).map (selfBudgetAt types) := by
    apply List.map_congr_left
    intro i _
    unfold countedSelfAt selfBudgetAt
    cases types[i]? with
    | none => rfl
    | some t =>
      exact self_angular_count t.sides t.step (by have := t.step_lt_half; omega)
  have hp : (indexPairs types.length).map (countedPairAt types) =
      (indexPairs types.length).map (pairBudgetAt types) := by
    apply List.map_congr_left
    rintro ⟨i, j⟩ hp
    obtain ⟨hij, hj⟩ := mem_indexPairs.mp hp
    have hi : i < types.length := by omega
    have hne : (⟨i, hi⟩ : Fin types.length) ≠ ⟨j, hj⟩ := by
      intro h
      have he : i = j := congrArg Fin.val h
      omega
    simpa only [countedPairAt, pairBudgetAt, dif_pos hi, dif_pos hj, pairBudget, List.get_eq_getElem,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.elim_some]
      using family_pair_angular_count types ⟨i, hi⟩ ⟨j, hj⟩ hne
  simp only [countedRegions, predictedRegions, hs, hp]

/-- Applying the upper-bound accounting directly to the paper's formula. -/
theorem predicted_regions_upper_from_euler (types : List StarType)
    (hn : 0 < types.length) (component : Nat → Nat) (c regions : Nat)
    (hcomponent : ∀ i < types.length, component i < c)
    (hsurj : ∀ j < c, ∃ i < types.length, component i = j)
    (actual : Nat × Nat → Nat)
    (hle : ∀ p ∈ indexPairs types.length, actual p ≤ pairBudgetAt types p)
    (hzero : ∀ p ∈ indexPairs types.length, component p.1 ≠ component p.2 → actual p = 0)
    (heuler : regions ≤ 1 + c + ((List.range types.length).map (selfBudgetAt types)).sum +
      ((indexPairs types.length).map actual).sum) :
    regions ≤ predictedRegions types := by
  have hpos : ∀ p ∈ indexPairs types.length, 1 ≤ pairBudgetAt types p := by
    rintro ⟨i, j⟩ hp
    obtain ⟨hij, hj⟩ := mem_indexPairs.mp hp
    have hi : i < types.length := by omega
    have h₁ := Nat.mul_pos types[i].sides_pos types[j].step_pos
    have h₂ := Nat.mul_pos types[j].sides_pos types[i].step_pos
    simp only [pairBudgetAt, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
      Option.elim_some, pairBudget]
    omega
  have hfit := region_upper_from_euler hn component hcomponent hsurj (selfBudgetAt types)
    actual (pairBudgetAt types) hle hpos hzero heuler
  cases types with
  | nil => simp at hn
  | cons t ts => exact hfit

def hexagram : StarType := ⟨6, 2, by decide, by decide⟩

def pentagram : StarType := ⟨5, 2, by decide, by decide⟩

private theorem twice_indexPairs_length (n : Nat) :
    2 * (indexPairs n).length + n = n * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    let row (d i : Nat) := ((List.range d).filter
      (fun j => decide (i < j))).map (fun j => (i, j))
    have hrows (i : Nat) (hi : i ∈ List.range n) :
        row (n + 1) i = row n i ++ [(i, n)] := by
      have hlt := List.mem_range.mp hi
      simp [row, List.range_succ (n := n), hlt]
    have hlength : (indexPairs (n + 1)).length = (indexPairs n).length + n := by
      change ((List.range (n + 1)).flatMap (row (n + 1))).length =
        ((List.range n).flatMap (row n)).length + n
      rw [List.range_succ, List.flatMap_append, List.flatMap_cons]
      have hnil : row (n + 1) n = [] := by
        have hh : (List.range (n + 1)).filter (fun j => decide (n < j)) = [] := by
          apply List.filter_eq_nil_iff.mpr
          intro x hx
          have := List.mem_range.mp hx
          simp [show ¬ n < x by omega]
        simp [row, hh]
      simp only [List.flatMap_nil, List.append_nil, hnil, List.length_flatMap]
      change ((List.range n).map (fun i => (row (n + 1) i).length)).sum =
        ((List.range n).map (fun i => (row n i).length)).sum + n
      have hlen :
          (List.range n).map (fun i => (row (n + 1) i).length) =
          (List.range n).map (fun i => (row n i).length + 1) := by
        apply List.map_congr_left
        intro i hi
        rw [hrows i hi, List.length_append]
        rfl
      rw [hlen, sum_map_add, sum_map_const, List.length_range, Nat.mul_one]
    rw [hlength]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

/-- Closed form for any number of hexagrams in the exact angular model. -/
theorem counted_hexagrams (n : Nat) :
    countedRegions (List.replicate n hexagram) =
      if n = 0 then 1 else 12 * n * n - 6 * n + 2 := by
  rw [counted_regions_eq_formula]
  by_cases hz : n = 0
  · subst n
    decide
  · have hself : (List.range n).map (selfBudgetAt (List.replicate n hexagram)) =
        (List.range n).map (fun _ => 6) := by
      apply List.map_congr_left
      intro i hi
      have his : i < (List.replicate n hexagram).length := by simpa using List.mem_range.mp hi
      rw [selfBudgetAt, List.getElem?_eq_getElem his]
      simp [selfBudget, hexagram]
    have hpair : (indexPairs n).map (pairBudgetAt (List.replicate n hexagram)) =
        (indexPairs n).map (fun _ => 24) := by
      apply List.map_congr_left
      rintro ⟨i, j⟩ hp
      obtain ⟨hij, hj⟩ := mem_indexPairs.mp hp
      have his : i < (List.replicate n hexagram).length := by simp; omega
      have hjs : j < (List.replicate n hexagram).length := by simpa
      rw [pairBudgetAt]
      simp only [List.getElem?_eq_getElem his, List.getElem?_eq_getElem hjs,
        Option.elim_some, List.getElem_replicate]
      decide
    rw [predictedRegions]
    simp only [List.isEmpty_iff, List.replicate_eq_nil_iff, hz, ↓reduceIte,
      List.length_replicate, hself, hpair, sum_map_const, List.length_range]
    have hcard := congrArg (12 * ·) (twice_indexPairs_length n)
    rw [Nat.mul_add, ← Nat.mul_assoc] at hcard
    rw [Nat.mul_assoc]
    omega

example : countedRegions [hexagram, hexagram, hexagram] = 92 := by decide
example : countedRegions [pentagram, hexagram] = 33 := by decide

end StarRegions
