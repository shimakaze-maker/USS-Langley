import Plane
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Card
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Basic

/-!
# Line intersections in arbitrary placements of regular stars

We count sign changes of the vertices around the circle. Each change
forces a distinct point where the line meets the circle. A cyclic step of
length `k` charges at most `k` adjacent changes.
-/

namespace StarRegions

open Set
open scoped ENat

noncomputable def circlePoint (p : Placement) (θ : ℝ) : Point :=
  (p.center.1 + p.radius * Real.cos θ, p.center.2 + p.radius * Real.sin θ)

noncomputable def vertexAngle (t : StarType) (p : Placement) (i : ℕ) : ℝ :=
  p.rotation + 2 * Real.pi * (i : ℝ) / (t.sides : ℝ)

private theorem vertexAngle_strictMono (t : StarType) (p : Placement) :
    StrictMono (vertexAngle t p) := by
  intro i j hij
  have hm : 0 < (t.sides : ℝ) := by exact_mod_cast t.sides_pos
  have hcast : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
  unfold vertexAngle
  have hτ : 0 < 2 * Real.pi := by positivity
  have h := div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hcast hτ) hm
  linarith only [h]

private theorem vertexAngle_zero (t : StarType) (p : Placement) :
    vertexAngle t p 0 = p.rotation := by simp [vertexAngle]

private theorem vertexAngle_period (t : StarType) (p : Placement) (i : ℕ) :
    vertexAngle t p (i + t.sides) = vertexAngle t p i + 2 * Real.pi := by
  have hm : (t.sides : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt t.sides_pos)
  unfold vertexAngle
  rw [Nat.cast_add, mul_add, add_div, mul_div_cancel_right₀ _ hm]
  ring

private theorem circlePoint_period (p : Placement) (θ : ℝ) :
    circlePoint p (θ + 2 * Real.pi) = circlePoint p θ := by
  simp [circlePoint, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem vertex_wrapped_succ (t : StarType) (p : Placement) {i : ℕ} (hi : i < t.sides) :
    figureVertex t p ((i + 1) % t.sides) = circlePoint p (vertexAngle t p (i + 1)) := by
  by_cases h : i + 1 < t.sides
  · rw [Nat.mod_eq_of_lt h]
    rfl
  · have he : i + 1 = 0 + t.sides := by omega
    rw [he, zero_add, Nat.mod_self]
    change circlePoint p (vertexAngle t p 0) = circlePoint p (vertexAngle t p t.sides)
    have hp : vertexAngle t p t.sides = vertexAngle t p 0 + 2 * Real.pi := by
      simpa only [zero_add] using vertexAngle_period t p 0
    rw [hp, circlePoint_period]

private theorem polar_eq_of_same_turn {θ φ : ℝ} (hl : -(2 * Real.pi) < θ - φ)
    (hu : θ - φ < 2 * Real.pi) (h : polar θ = polar φ) : θ = φ := by
  have hc : Real.cos θ = Real.cos φ := congrArg Prod.fst h
  have hs : Real.sin θ = Real.sin φ := congrArg Prod.snd h
  apply sub_eq_zero.mp
  apply (Real.cos_eq_one_iff_of_lt_of_lt hl hu).mp
  rw [Real.cos_sub, hc, hs]
  nlinarith only [Real.sin_sq_add_cos_sq φ]

noncomputable def signedVertex (t : StarType) (p : Placement) (normal : Point)
    (level : ℝ) (i : ℕ) : ℝ :=
  dot normal (figureVertex t p i) - level

private noncomputable def signedCircle (p : Placement) (normal : Point) (level θ : ℝ) : ℝ :=
  dot normal (circlePoint p θ) - level

private theorem signedCircle_continuous (p : Placement) (normal : Point) (level : ℝ) :
    Continuous (signedCircle p normal level) := by
  unfold signedCircle dot circlePoint
  fun_prop

private theorem circle_root_of_sign_change (t : StarType) (p : Placement)
    (normal : Point) (level : ℝ) {i : ℕ} (hi : i < t.sides)
    (h₀ : signedVertex t p normal level i ≠ 0)
    (h₁ : signedVertex t p normal level ((i + 1) % t.sides) ≠ 0)
    (hchange : (0 < signedVertex t p normal level i) ≠
      (0 < signedVertex t p normal level ((i + 1) % t.sides))) :
    ∃ x ∈ Ioo (vertexAngle t p i) (vertexAngle t p (i + 1)),
      signedCircle p normal level x = 0 := by
  let f := signedCircle p normal level
  let a := vertexAngle t p i
  let b := vertexAngle t p (i + 1)
  have ha : f a = signedVertex t p normal level i := rfl
  have hb : f b = signedVertex t p normal level ((i + 1) % t.sides) := by
    unfold f b signedCircle signedVertex
    rw [vertex_wrapped_succ t p hi]
  have hab : a < b := vertexAngle_strictMono t p (by omega : i < i + 1)
  have hcont := signedCircle_continuous p normal level
  have hx : 0 ∈ f '' Icc a b := by
    by_cases hs : 0 < f a
    · have hnot : ¬ 0 < f b := by
        intro h
        apply hchange
        rw [← ha, ← hb]
        exact propext ⟨fun _ => h, fun _ => hs⟩
      exact intermediate_value_Icc' hab.le hcont.continuousOn ⟨le_of_not_gt hnot, hs.le⟩
    · have hyes : 0 < f b := by
        by_contra hn
        apply hchange
        rw [← ha, ← hb]
        exact propext ⟨fun h => (hs h).elim, fun h => (hn h).elim⟩
      exact intermediate_value_Icc hab.le hcont.continuousOn ⟨le_of_not_gt hs, hyes.le⟩
  obtain ⟨x, hx, hz⟩ := hx
  have hxa : a < x := by
    refine hx.1.lt_of_ne ?_
    rintro rfl
    exact h₀ (ha ▸ hz)
  have hxb : x < b := by
    refine hx.2.lt_of_ne ?_
    rintro rfl
    exact h₁ (hb ▸ hz)
  exact ⟨x, ⟨hxa, hxb⟩, hz⟩

private theorem normSq_polar (θ : ℝ) : normSq (polar θ) = 1 := by
  dsimp [normSq, polar]
  linarith only [Real.sin_sq_add_cos_sq θ]

private theorem linear_unit_eq_of_zero (p : Placement) (normal : Point) (level θ : ℝ)
    (hz : signedCircle p normal level θ = 0) :
    dot normal (polar θ) = (level - dot normal p.center) / p.radius := by
  apply (eq_div_iff p.radius_pos.ne').mpr
  unfold signedCircle circlePoint dot polar at *
  dsimp at *
  nlinarith only [hz]

/-- A line avoiding all vertices has at most two sign changes around the
circumcircle, even when it does not meet the circle at all. -/
theorem adjacent_line_changes_le_two (t : StarType) (p : Placement) (normal : Point) (level : ℝ)
    (hnormal : 0 < normSq normal)
    (hzero : ∀ i < t.sides, signedVertex t p normal level i ≠ 0) :
    cyclicDisagreements t.sides 1
      (fun i => decide (0 < signedVertex t p normal level i)) ≤ 2 := by
  classical
  let positive := fun i => 0 < signedVertex t p normal level i
  let test := fun i => (decide (positive i) != decide (positive ((i + 1) % t.sides)))
  let indices := (List.range t.sides).filter test
  let s := indices.toFinset
  have hs : s.card = cyclicDisagreements t.sides 1 (fun i => decide (positive i)) := by
    change indices.toFinset.card = (List.range t.sides).countP test
    rw [List.toFinset_card_of_nodup (List.nodup_range.filter _), List.countP_eq_length_filter]
  have hroot (i : ℕ) (hi : i ∈ s) :
      ∃ x ∈ Ioo (vertexAngle t p i) (vertexAngle t p (i + 1)),
        signedCircle p normal level x = 0 := by
    have hx := List.mem_filter.mp (List.mem_toFinset.mp hi)
    have hir := List.mem_range.mp hx.1
    have hmod := Nat.mod_lt (i + 1) t.sides_pos
    have hne : positive i ≠ positive ((i + 1) % t.sides) := by
      intro he
      have : test i = false := by simp [test, he]
      simp [this] at hx
    exact circle_root_of_sign_change t p normal level hir (hzero _ hir) (hzero _ hmod) hne
  let root (i : s) := Classical.choose (hroot i.val i.property)
  have hspec (i : s) := Classical.choose_spec (hroot i.val i.property)
  have hmem_range (i : s) : i.val < t.sides :=
    List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp i.property)).1
  have hrange (i : s) : p.rotation < root i ∧ root i < p.rotation + 2 * Real.pi := by
    have hlo := (vertexAngle_strictMono t p).monotone (Nat.zero_le i.val)
    rw [vertexAngle_zero] at hlo
    have hhi := (vertexAngle_strictMono t p).monotone
      (show i.val + 1 ≤ 0 + t.sides by have := hmem_range i; omega)
    rw [vertexAngle_period, vertexAngle_zero] at hhi
    exact ⟨hlo.trans_lt (hspec i).1.1, (hspec i).1.2.trans_le hhi⟩
  have hinj : Function.Injective (fun i : s => polar (root i)) := by
    intro i j he
    have hi := hrange i
    have hj := hrange j
    have heq : root i = root j :=
      polar_eq_of_same_turn (by linarith only [hi.1, hj.2])
        (by linarith only [hi.2, hj.1]) he
    have hdisj (a b : s) (hab : a.val < b.val) : root a < root b := by
      have hb := (vertexAngle_strictMono t p).monotone (show a.val + 1 ≤ b.val by omega)
      exact (hspec a).1.2.trans (hb.trans_lt (hspec b).1.1)
    apply Subtype.ext
    rcases lt_trichotomy i.val j.val with h | h | h
    · exact False.elim ((ne_of_lt (hdisj i j h)) heq)
    · exact h
    · exact False.elim ((ne_of_lt (hdisj j i h)) heq.symm)
  have hcard : Fintype.card s ≤ 2 := by
    by_contra! ht
    obtain ⟨a, b, c, hab, hac, hbc⟩ := Fintype.two_lt_card_iff.mp ht
    apply hbc
    apply hinj
    exact at_most_two_unit_points_on_line normal (polar (root a)) (polar (root b))
      (polar (root c)) _ hnormal (normSq_polar _) (normSq_polar _) (normSq_polar _)
      (linear_unit_eq_of_zero p normal level _ (hspec a).2)
      (linear_unit_eq_of_zero p normal level _ (hspec b).2)
      (linear_unit_eq_of_zero p normal level _ (hspec c).2)
      (fun h => hab (hinj h)) (fun h => hac (hinj h))
  simpa only [Fintype.card_coe, hs] using hcard

/-- A line that avoids the regular vertices has at most `2*k` crossed sides. -/
theorem line_crossed_sides_le (t : StarType) (p : Placement) (normal : Point) (level : ℝ)
    (hnormal : 0 < normSq normal)
    (hzero : ∀ i < t.sides, signedVertex t p normal level i ≠ 0) :
    cyclicDisagreements t.sides t.step (fun i => decide (0 < signedVertex t p normal level i)) ≤
      2 * t.step := by
  have hh := cyclic_disagreements_le t.sides t.step
    (fun i => decide (0 < signedVertex t p normal level i))
  exact hh.trans (by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ (adjacent_line_changes_le_two t p normal level hnormal hzero))

private theorem figureVertex_period (t : StarType) (p : Placement) (i : ℕ) :
    figureVertex t p (i + t.sides) = figureVertex t p i := by
  change circlePoint p (vertexAngle t p (i + t.sides)) = circlePoint p (vertexAngle t p i)
  rw [vertexAngle_period, circlePoint_period]

private theorem figureVertex_add_multiple (t : StarType) (p : Placement) (i q : ℕ) :
    figureVertex t p (i + t.sides * q) = figureVertex t p i := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, figureVertex_period, ih]

theorem figureVertex_mod (t : StarType) (p : Placement) (i : ℕ) :
    figureVertex t p (i % t.sides) = figureVertex t p i := by
  conv => rhs; rw [← Nat.mod_add_div i t.sides]
  rw [figureVertex_add_multiple]

private theorem select_small_nonzero (a : ℕ → ℝ) (n : ℕ) :
    ∃ ε > (0 : ℝ), ∀ i < n, a i ≠ 0 → ε < |a i| := by
  induction n with
  | zero => exact ⟨1, zero_lt_one, by simp⟩
  | succ n ih =>
    obtain ⟨ε, hε, he⟩ := ih
    by_cases hz : a n = 0
    · refine ⟨ε, hε, ?_⟩
      intro i hi hni
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact he i h hni
      · exact (hni hz).elim
    · let d := min ε (|a n| / 2)
      have hd : 0 < d := lt_min hε (by positivity)
      refine ⟨d, hd, ?_⟩
      intro i hi hni
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact (min_le_left ..).trans_lt (he i h hni)
      · exact (min_le_right ..).trans_lt (by
          have hh := abs_pos.mpr hz
          linarith only [hh])

noncomputable def realLineSide (x : ℝ) : LineSide := by
  classical
  exact if x = 0 then .onLine else if 0 < x then .positive else .negative

@[simp] theorem realLineSide_onLine_iff (x : ℝ) : realLineSide x = .onLine ↔ x = 0 := by
  unfold realLineSide
  by_cases hx : x = 0 <;> by_cases hp : 0 < x <;> simp [hx, hp]

private theorem realLineSide_pos (x : ℝ) (hx : 0 < x) : realLineSide x = .positive := by
  simp [realLineSide, ne_of_gt hx, hx]

private theorem realLineSide_neg (x : ℝ) (hx : x < 0) : realLineSide x = .negative := by
  simp [realLineSide, ne_of_lt hx, not_lt.mpr hx.le]

theorem arbitrary_line_sign_budget (t : StarType) (p : Placement) (normal : Point) (level : ℝ)
    (hnormal : 0 < normSq normal) :
    let h := signedVertex t p normal level
    let s i := realLineSide (h i)
    let next i := (i + t.step) % t.sides
    ((List.range t.sides).countP (fun i => decide
      (s i ≠ .onLine ∧ s (next i) ≠ .onLine ∧ s i ≠ s (next i)))) +
    ((List.range t.sides).countP (fun i => decide (s i = .onLine))) -
    ((List.range t.sides).countP (fun i => decide (s i = .onLine ∧ s (next i) = .onLine))) ≤
      2 * t.step := by
  classical
  let h := signedVertex t p normal level
  let s := fun i => realLineSide (h i)
  obtain ⟨ε, hε, hsmall⟩ := select_small_nonzero h t.sides
  have hp (i : ℕ) : signedVertex t p normal (level - ε) i = h i + ε := by
    unfold h signedVertex
    ring
  have hm (i : ℕ) : signedVertex t p normal (level + ε) i = h i - ε := by
    unfold h signedVertex
    ring
  have heval (i : ℕ) (hi : i < t.sides) :
      shiftedSide true (s i) = decide (0 < h i + ε) ∧
      shiftedSide false (s i) = decide (0 < h i - ε) ∧
      h i + ε ≠ 0 ∧ h i - ε ≠ 0 := by
    rcases lt_trichotomy (h i) 0 with hn | hz | hp
    · have hb : ε < -(h i) := by
        simpa only [abs_of_neg hn] using hsmall i hi (ne_of_lt hn)
      have hpn : h i + ε < 0 := by linarith only [hb]
      have hmn : h i - ε < 0 := by linarith only [hn, hε]
      have he : s i = .negative := realLineSide_neg _ hn
      simp [he, shiftedSide, not_lt.mpr hpn.le, not_lt.mpr hmn.le,
        ne_of_lt hpn, ne_of_lt hmn]
    · have he : s i = .onLine := (realLineSide_onLine_iff _).mpr hz
      simp [he, shiftedSide, hz, hε, hε.ne', hε.le]
    · have hb : ε < h i := by
        simpa only [abs_of_pos hp] using hsmall i hi (ne_of_gt hp)
      have hpp : 0 < h i + ε := by linarith only [hp, hε]
      have hmp : 0 < h i - ε := by linarith only [hb]
      have he : s i = .positive := realLineSide_pos _ hp
      simp [he, shiftedSide, hpp, hmp, ne_of_gt hpp, ne_of_gt hmp]
  have hb₁ := line_crossed_sides_le t p normal (level - ε) hnormal (by
    intro i hi
    rw [hp]
    exact (heval i hi).2.2.1)
  have hb₂ := line_crossed_sides_le t p normal (level + ε) hnormal (by
    intro i hi
    rw [hm]
    exact (heval i hi).2.2.2)
  apply degenerate_cut_le t.sides t.step _ s
  · suffices hcount : (List.range t.sides).countP (fun i => shiftedSide true (s i) !=
        shiftedSide true (s ((i + t.step) % t.sides))) =
        cyclicDisagreements t.sides t.step
          (fun i => decide (0 < signedVertex t p normal (level - ε) i)) by
      rw [hcount]
      exact hb₁
    unfold cyclicDisagreements
    apply List.countP_congr
    intro i hi
    simp only [hp, (heval i (List.mem_range.mp hi)).1,
      (heval _ (Nat.mod_lt _ t.sides_pos)).1]
  · suffices hcount : (List.range t.sides).countP (fun i => shiftedSide false (s i) !=
        shiftedSide false (s ((i + t.step) % t.sides))) =
        cyclicDisagreements t.sides t.step
          (fun i => decide (0 < signedVertex t p normal (level + ε) i)) by
      rw [hcount]
      exact hb₂
    unfold cyclicDisagreements
    apply List.countP_congr
    intro i hi
    simp only [hm, (heval i (List.mem_range.mp hi)).2.1,
      (heval _ (Nat.mod_lt _ t.sides_pos)).2.1]


/-- An affine line specified by its normal and level. -/
def affineLine (normal : Point) (level : ℝ) : Set Point :=
  {x | dot normal x = level}

theorem closedSegment_eq_segment (x y : Point) :
    closedSegment x y = segment ℝ x y := by
  rw [segment_eq_image]
  ext z
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    exact ⟨u, hu, rfl⟩

theorem convex_affineLine (normal : Point) (level : ℝ) :
    Convex ℝ (affineLine normal level) := by
  intro x hx y hy a b ha hb hab
  have ex : dot normal x = level := hx
  have ey : dot normal y = level := hy
  change dot normal (a • x + b • y) = level
  have hlin : dot normal (a • x + b • y) = a * dot normal x + b * dot normal y := by
    change normal.1 * (a * x.1 + b * y.1) + normal.2 * (a * x.2 + b * y.2) =
      a * (normal.1 * x.1 + normal.2 * x.2) + b * (normal.1 * y.1 + normal.2 * y.2)
    ring
  rw [hlin, ex, ey, ← add_mul, hab, one_mul]

private theorem dot_affinePoint (n x y : Point) (u : ℝ) :
    dot n (affinePoint x y u) = (1 - u) * dot n x + u * dot n y := by
  dsimp [dot, affinePoint]
  ring

private theorem closedSegment_subset_affineLine {n x y : Point} {d : ℝ}
    (hx : x ∈ affineLine n d) (hy : y ∈ affineLine n d) :
    closedSegment x y ⊆ affineLine n d := by
  rw [closedSegment_eq_segment]
  exact (convex_affineLine n d).segment_subset hx hy

private theorem eval_lin_on_circle (p : Placement) (n : Point) (φ : ℝ) :
    dot n (circlePoint p φ) = dot n p.center + p.radius * dot n (polar φ) := by
  dsimp [dot, circlePoint, polar]
  ring

private theorem dot_polar_polar (θ φ : ℝ) : dot (polar θ) (polar φ) = Real.cos (φ - θ) := by
  rw [Real.cos_sub]
  dsimp [dot, polar]
  ring

/-- The supporting line of any side of an arbitrarily placed star. -/
theorem exists_support_line (t : StarType) (p : Placement) (i : ℕ) :
    ∃ n : Point, ∃ d : ℝ, 0 < normSq n ∧
      closedSegment (figureVertex t p i) (figureVertex t p (i + t.step)) ⊆ affineLine n d := by
  let φ := vertexAngle t p i
  let α := halfEdgeAngle t
  let θ := φ + α
  let n := polar θ
  let d := dot n p.center + p.radius * Real.cos α
  have he : vertexAngle t p (i + t.step) = θ + α := by
    unfold θ φ α vertexAngle halfEdgeAngle
    rw [Nat.cast_add, mul_add, add_div]
    ring
  refine ⟨n, d, by dsimp [n]; rw [normSq_polar]; norm_num, ?_⟩
  apply closedSegment_subset_affineLine
  · change dot n (circlePoint p φ) = d
    rw [eval_lin_on_circle, show dot n (polar φ) = Real.cos α by
      dsimp only [n]
      rw [dot_polar_polar, show φ - θ = -α by dsimp [θ]; ring, Real.cos_neg]]
  · change dot n (circlePoint p (vertexAngle t p (i + t.step))) = d
    rw [he, eval_lin_on_circle, show dot n (polar (θ + α)) = Real.cos α by
      dsimp only [n]
      rw [dot_polar_polar, add_sub_cancel_left]]

private theorem segment_hit_cases {normal x y z : Point} {level : ℝ}
    (hz : z ∈ affineLine normal level ∩ closedSegment x y) :
    let a := dot normal x - level
    let b := dot normal y - level
    (a = 0 ∧ b = 0) ∨
      (a = 0 ∧ z = x) ∨ (b = 0 ∧ z = y) ∨
      (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0) := by
  dsimp only
  obtain ⟨hline, u, hu, rfl⟩ := hz
  have hf : dot normal (affinePoint x y u) = level := hline
  rw [dot_affinePoint] at hf
  let a := dot normal x - level
  let b := dot normal y - level
  have hh : (1 - u) * a + u * b = 0 := by
    unfold a b
    linarith only [hf]
  change (a = 0 ∧ b = 0) ∨
    (a = 0 ∧ affinePoint x y u = x) ∨ (b = 0 ∧ affinePoint x y u = y) ∨
    (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact Or.inl ⟨ha, hb⟩
    · have hu0 : u = 0 := by
        rw [ha, mul_zero, zero_add] at hh
        exact (mul_eq_zero.mp hh).resolve_right hb
      exact Or.inr (Or.inl ⟨ha, by rw [hu0]; simp [affinePoint]⟩)
  · by_cases hb : b = 0
    · have hu1 : u = 1 := by
        rw [hb, mul_zero, add_zero] at hh
        exact (sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_right ha)).symm
      exact Or.inr (Or.inr (Or.inl ⟨hb, by rw [hu1]; simp [affinePoint]⟩))
    · have hu0 : 0 < u := lt_of_le_of_ne hu.1 (by intro he; rw [← he] at hh; simp [ha] at hh)
      have hu1 : u < 1 := lt_of_le_of_ne hu.2 (by intro he; rw [he] at hh; simp [hb] at hh)
      have hw : 0 < 1 - u := sub_pos.mpr hu1
      rcases lt_or_gt_of_ne ha with hneg | hpos
      · have hb' : 0 < b := by
          by_contra! hn
          exact (ne_of_lt (add_neg_of_neg_of_nonpos
            (mul_neg_of_pos_of_neg hw hneg) (mul_nonpos_of_nonneg_of_nonpos hu0.le hn))) hh
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hneg, hb'⟩)))
      · have hb' : b < 0 := by
          by_contra! hn
          exact (ne_of_gt (add_pos_of_pos_of_nonneg
            (mul_pos hw hpos) (mul_nonneg hu0.le hn))) hh
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hpos, hb'⟩)))

private noncomputable def verticesOnLine (t : StarType) (p : Placement)
    (normal : Point) (level : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range t.sides).filter (fun i => figureVertex t p i ∈ affineLine normal level)

private theorem vertex_on_affineLine_le_two (t : StarType) (p : Placement)
    (normal : Point) (level : ℝ) (hn : 0 < normSq normal) :
    (verticesOnLine t p normal level).card ≤ 2 := by
  classical
  let F := verticesOnLine t p normal level
  change F.card ≤ 2
  by_contra! h
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp h
  have angleBounds (i : ℕ) (hi : i ∈ F) :
      p.rotation ≤ vertexAngle t p i ∧ vertexAngle t p i < p.rotation + 2 * Real.pi := by
    have hlo := (vertexAngle_strictMono t p).monotone (Nat.zero_le i)
    rw [vertexAngle_zero] at hlo
    have hir : i < t.sides := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hhi := (vertexAngle_strictMono t p) (show i < 0 + t.sides by simpa only [zero_add] using hir)
    rw [vertexAngle_period, vertexAngle_zero] at hhi
    exact ⟨hlo, hhi⟩
  have polar_ne (i j : ℕ) (hi : i ∈ F) (hj : j ∈ F) (hne : i ≠ j) :
      polar (vertexAngle t p i) ≠ polar (vertexAngle t p j) := by
    intro he
    obtain ⟨hi₁, hi₂⟩ := angleBounds i hi
    obtain ⟨hj₁, hj₂⟩ := angleBounds j hj
    apply hne ((vertexAngle_strictMono t p).injective ?_)
    exact polar_eq_of_same_turn (by linarith only [hi₁, hj₂]) (by linarith only [hi₂, hj₁]) he
  have heval (i : ℕ) (hi : i ∈ F) :
      dot normal (polar (vertexAngle t p i)) = (level - dot normal p.center) / p.radius := by
    apply linear_unit_eq_of_zero
    have he : dot normal (figureVertex t p i) = level := (Finset.mem_filter.mp hi).2
    exact sub_eq_zero.mpr he
  exact polar_ne b c hb hc hbc (at_most_two_unit_points_on_line normal
    (polar (vertexAngle t p a)) (polar (vertexAngle t p b)) (polar (vertexAngle t p c)) _
    hn (normSq_polar _) (normSq_polar _) (normSq_polar _) (heval a ha) (heval b hb)
    (heval c hc) (polar_ne a b ha hb hab) (polar_ne a c ha hc hac))

private theorem step_mod_ne {m i k : ℕ} (hi : i < m) (hk₁ : 0 < k) (hk₂ : k < m) :
    (i + k) % m ≠ i := by
  by_cases hh : i + k < m
  · rw [Nat.mod_eq_of_lt hh]
    omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem countP_range_filter_card (m : ℕ) (test : ℕ → Bool) :
    (List.range m).countP test = ((Finset.range m).filter (fun i => test i = true)).card := by
  have hf : ((List.range m).filter test).toFinset =
      (Finset.range m).filter (fun i => test i = true) := by
    ext i
    simp
  rw [← hf, List.toFinset_card_of_nodup (List.nodup_range.filter _),
    List.countP_eq_length_filter]


noncomputable def figureSide (t : StarType) (p : Placement) (i : ℕ) : Set Point :=
  closedSegment (figureVertex t p i) (figureVertex t p (i + t.step))

theorem figure_mem_side (t : StarType) (p : Placement) (x : Point) :
    x ∈ figure t p ↔ ∃ i < t.sides, x ∈ figureSide t p i := by
  unfold figure
  constructor
  · intro h
    obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact ⟨i.val, i.isLt, hi⟩
  · rintro ⟨i, hi, hx⟩
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hx⟩

/-- An exact finite list of convex sets covering a set. -/
structure ConvexCover (S : Set Point) where
  pieces : List (Set Point)
  convex : ∀ U ∈ pieces, Convex ℝ U
  covers : ∀ x, x ∈ S ↔ ∃ U ∈ pieces, x ∈ U

/-- The line cut can be covered by at most `2*k` convex subsets. In a
degenerate cut, a contained side replaces the two individual endpoints. -/
theorem exists_line_convex_cover (t : StarType) (p : Placement) (normal : Point) (level : ℝ)
    (hnormal : 0 < normSq normal) :
    ∃ C : ConvexCover (affineLine normal level ∩ figure t p), C.pieces.length ≤ 2 * t.step := by
  classical
  let L := affineLine normal level
  let on := verticesOnLine t p normal level
  let n := t.sides
  let k := t.step
  let next i := (i + k) % n
  let h := signedVertex t p normal level
  let s i := realLineSide (h i)
  let cross := (Finset.range n).filter (fun i =>
    s i ≠ .onLine ∧ s (next i) ≠ .onLine ∧ s i ≠ s (next i))
  let both := (Finset.range n).filter (fun i => s i = .onLine ∧ s (next i) = .onLine)
  let edge i := L ∩ figureSide t p i
  let vertex i := ({figureVertex t p i} : Set Point)
  have hon (i : ℕ) : i ∈ on ↔ i < n ∧ h i = 0 := by
    change i ∈ (Finset.range n).filter (fun j => figureVertex t p j ∈ affineLine normal level) ↔ _
    rw [Finset.mem_filter, Finset.mem_range]
    simp only [h, affineLine, mem_ofPred_eq, signedVertex, sub_eq_zero]
  have hb (i : ℕ) : i ∈ both ↔ i < n ∧ h i = 0 ∧ h (next i) = 0 := by
    simp [both, s]
  have hnex (i : ℕ) : next i < n := Nat.mod_lt _ t.sides_pos
  have hnex_ne (i : ℕ) (hi : i < n) : next i ≠ i :=
    step_mod_ne hi t.step_pos (by have := t.step_lt_half; omega)
  have hcBound : cross.card + on.card - both.card ≤ 2 * k := by
    have ha := arbitrary_line_sign_budget t p normal level hnormal
    have hc : (List.range n).countP (fun i => decide
        (s i ≠ .onLine ∧ s (next i) ≠ .onLine ∧ s i ≠ s (next i))) = cross.card := by
      rw [countP_range_filter_card]
      congr 1
      ext i
      simp [cross]
    have hz : (List.range n).countP (fun i => decide (s i = .onLine)) = on.card := by
      rw [countP_range_filter_card]
      congr 1
      ext i
      rw [hon]
      simp [h, s]
    have hw : (List.range n).countP (fun i => decide (s i = .onLine ∧ s (next i) = .onLine)) =
        both.card := by
      rw [countP_range_filter_card]
      congr 1
      ext i
      simp [both]
    change (List.range n).countP (fun i => decide
      (s i ≠ .onLine ∧ s (next i) ≠ .onLine ∧ s i ≠ s (next i))) +
      (List.range n).countP (fun i => decide (s i = .onLine)) -
      (List.range n).countP (fun i => decide (s i = .onLine ∧ s (next i) = .onLine)) ≤
      2 * k at ha
    rwa [hc, hz, hw] at ha
  have heConv (i : ℕ) : Convex ℝ (edge i) := by
    unfold edge figureSide
    rw [closedSegment_eq_segment]
    exact (convex_affineLine normal level).inter (convex_segment ..)
  have hsideEnd (i : ℕ) : figureVertex t p (next i) = figureVertex t p (i + k) :=
    figureVertex_mod t p _
  have hvertex (i : ℕ) (hi : i ∈ on) : vertex i ⊆ L ∩ figure t p := by
    intro x hx
    have he : x = figureVertex t p i := (mem_singleton_iff.mp hx)
    subst x
    obtain ⟨hir, hz⟩ := (hon i).mp hi
    refine ⟨sub_eq_zero.mp hz, (figure_mem_side t p _).mpr ⟨i, hir, ?_⟩⟩
    unfold figureSide
    rw [closedSegment_eq_segment]
    exact left_mem_segment ℝ _ _
  have hedge (i : ℕ) (hi : i < n) : edge i ⊆ L ∩ figure t p := by
    intro x hx
    exact ⟨hx.1, (figure_mem_side t p x).mpr ⟨i, hi, hx.2⟩⟩
  have hpartition {x : Point} (hx : x ∈ L ∩ figure t p) :
      (∃ i ∈ cross, x ∈ edge i) ∨ (∃ i ∈ on, x ∈ vertex i) ∨ (∃ i ∈ both, x ∈ edge i) := by
    obtain ⟨i, hi, hxi⟩ := (figure_mem_side t p x).mp hx.2
    have hs' := segment_hit_cases (show x ∈ L ∩ figureSide t p i from ⟨hx.1, hxi⟩)
    have cases :
        (h i = 0 ∧ h (next i) = 0) ∨
        (h i = 0 ∧ x = figureVertex t p i) ∨
        (h (next i) = 0 ∧ x = figureVertex t p (next i)) ∨
        (h i < 0 ∧ 0 < h (next i)) ∨ (0 < h i ∧ h (next i) < 0) := by
      simpa only [h, signedVertex, hsideEnd] using hs'
    rcases cases with hz | hz | hz | hneg | hpos
    · exact Or.inr (Or.inr ⟨i, (hb i).mpr ⟨hi, hz⟩, hx.1, hxi⟩)
    · exact Or.inr (Or.inl ⟨i, (hon i).mpr ⟨hi, hz.1⟩, hz.2⟩)
    · exact Or.inr (Or.inl ⟨next i, (hon _).mpr ⟨hnex i, hz.1⟩, hz.2⟩)
    · refine Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, hx.1, hxi⟩
      simp [s, realLineSide_neg _ hneg.1, realLineSide_pos _ hneg.2]
    · refine Or.inl ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ?_⟩, hx.1, hxi⟩
      simp [s, realLineSide_pos _ hpos.1, realLineSide_neg _ hpos.2]
  by_cases hbne : both.Nonempty
  · obtain ⟨a, ha⟩ := hbne
    obtain ⟨har, ha₁, ha₂⟩ := (hb a).mp ha
    have haneq := hnex_ne a har
    have htwin : ({a, next a} : Finset ℕ) ⊆ on := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (hon _).mpr ⟨har, ha₁⟩
      · rw [Finset.mem_singleton.mp hi]
        exact (hon _).mpr ⟨hnex a, ha₂⟩
    have htwinCard : ({a, next a} : Finset ℕ).card = 2 := by simp [Finset.card_pair haneq.symm]
    have hcall : on.card ≤ 2 := vertex_on_affineLine_le_two t p normal level hnormal
    have heq : on = {a, next a} :=
      (Finset.eq_of_subset_of_card_le htwin (by rw [htwinCard]; exact hcall)).symm
    have hboth_eq : both = {a} := by
      apply Finset.eq_singleton_iff_unique_mem.mpr
      refine ⟨ha, ?_⟩
      intro b hb'
      obtain ⟨hbr, hb₁, hb₂⟩ := (hb b).mp hb'
      have hbo : b ∈ ({a, next a} : Finset ℕ) := heq ▸ (hon b).mpr ⟨hbr, hb₁⟩
      have hbn : next b ∈ ({a, next a} : Finset ℕ) := heq ▸ (hon _).mpr ⟨hnex b, hb₂⟩
      rcases Finset.mem_insert.mp hbo with he | he
      · exact he
      · have heb := Finset.mem_singleton.mp he
        rcases Finset.mem_insert.mp hbn with hback | hsame
        · have hw : (a + (2 * k)) % n = a := by
            calc
              _ = (a + k + k) % n := by rw [show a + 2 * k = a + k + k by omega]
              _ = next (next a) := (Nat.mod_add_mod (a + k) n k).symm
              _ = next b := by rw [← heb]
              _ = _ := hback
          exact False.elim (step_mod_ne har (by have := t.step_pos; omega)
            t.step_lt_half hw)
        · have hsame' := Finset.mem_singleton.mp hsame
          exact False.elim (hnex_ne b hbr (hsame'.trans heb.symm))
    have htwo : on.card = 2 := by rw [heq, htwinCard]
    have hone : both.card = 1 := by rw [hboth_eq, Finset.card_singleton]
    have hcontains : ∀ i ∈ on, vertex i ⊆ edge a := by
      intro i hi x hx
      have hi' := heq ▸ hi
      rcases Finset.mem_insert.mp hi' with he | he
      · subst i
        have hx' : x = figureVertex t p a := mem_singleton_iff.mp hx
        subst x
        refine ⟨sub_eq_zero.mp ha₁, ?_⟩
        unfold figureSide
        rw [closedSegment_eq_segment]
        exact left_mem_segment ℝ _ _
      · have hiv := Finset.mem_singleton.mp he
        have hx' : x = figureVertex t p i := mem_singleton_iff.mp hx
        rw [hiv, hsideEnd] at hx'
        rw [hx']
        refine ⟨?_, ?_⟩
        · have h := sub_eq_zero.mp ha₂
          change dot normal (figureVertex t p (next a)) = level at h
          rwa [hsideEnd] at h
        · unfold figureSide
          rw [closedSegment_eq_segment]
          exact right_mem_segment ℝ _ _
    let ls := cross.toList.map edge ++ [edge a]
    refine ⟨⟨ls, ?_, ?_⟩, ?_⟩
    · intro U hU
      rcases List.mem_append.mp hU with hp | hp
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
        exact heConv i
      · obtain rfl := List.mem_singleton.mp hp
        exact heConv a
    · intro x
      constructor
      · intro hx
        rcases hpartition hx with ⟨i, hi, hx'⟩ | ⟨i, hi, hx'⟩ | ⟨i, hi, hx'⟩
        · exact ⟨edge i, List.mem_append_left _ (List.mem_map.mpr
            ⟨i, Finset.mem_toList.mpr hi, rfl⟩), hx'⟩
        · exact ⟨edge a, List.mem_append_right _ List.mem_cons_self, hcontains i hi hx'⟩
        · rw [hboth_eq, Finset.mem_singleton] at hi
          subst i
          exact ⟨edge a, List.mem_append_right _ List.mem_cons_self, hx'⟩
      · rintro ⟨U, hU, hx⟩
        rcases List.mem_append.mp hU with hp | hp
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
          exact hedge i (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1) hx
        · obtain rfl := List.mem_singleton.mp hp
          exact hedge a har hx
    · simp only [ls, List.length_append, List.length_map, Finset.length_toList,
        List.length_singleton]
      rw [htwo, hone] at hcBound
      omega
  · have hbempty : both = ∅ := Finset.not_nonempty_iff_eq_empty.mp hbne
    let ls := cross.toList.map edge ++ on.toList.map vertex
    refine ⟨⟨ls, ?_, ?_⟩, ?_⟩
    · intro U hU
      rcases List.mem_append.mp hU with hp | hp
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
        exact heConv i
      · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
        exact convex_singleton _
    · intro x
      constructor
      · intro hx
        rcases hpartition hx with ⟨i, hi, hx'⟩ | ⟨i, hi, hx'⟩ | ⟨i, hi, _⟩
        · exact ⟨edge i, List.mem_append_left _ (List.mem_map.mpr
            ⟨i, Finset.mem_toList.mpr hi, rfl⟩), hx'⟩
        · exact ⟨vertex i, List.mem_append_right _ (List.mem_map.mpr
            ⟨i, Finset.mem_toList.mpr hi, rfl⟩), hx'⟩
        · simp [hbempty] at hi
      · rintro ⟨U, hU, hx⟩
        rcases List.mem_append.mp hU with hp | hp
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
          exact hedge i (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).1) hx
        · obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
          exact hvertex i (Finset.mem_toList.mp hi) hx
    · simp only [ls, List.length_append, List.length_map, Finset.length_toList]
      simpa only [hbempty, Finset.card_empty, Nat.sub_zero] using hcBound


/-- Cardinality of the connected components of a subset with its induced topology. -/
noncomputable def componentCount (S : Set Point) : ℕ∞ :=
  ENat.card (ConnectedComponents ↥S)

theorem ConvexCover.componentCount_le {S : Set Point} (C : ConvexCover S) :
    componentCount S ≤ (C.pieces.length : ℕ∞) := by
  classical
  let I := {j : Fin C.pieces.length // (C.pieces.get j).Nonempty}
  let point (i : I) : Point := i.2.some
  have hmem (i : I) : point i ∈ C.pieces.get i.val := i.2.some_mem
  have hsub (j : Fin C.pieces.length) : C.pieces.get j ⊆ S := by
    intro x hx
    exact (C.covers x).mpr ⟨_, List.get_mem _ _, hx⟩
  let xS (i : I) : S := ⟨point i, hsub i.val (hmem i)⟩
  let f (i : I) : ConnectedComponents ↥S := ConnectedComponents.mk (xS i)
  have hs : Function.Surjective f := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨U, hU, hxU⟩ := (C.covers x.val).mp x.property
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp hU
    let i : I := ⟨j, ⟨x, hj ▸ hxU⟩⟩
    refine ⟨i, ?_⟩
    have hh : x.val ∈ connectedComponentIn S (point i) :=
      ((C.convex _ (List.get_mem _ _)).isPreconnected.subset_connectedComponentIn
        (hmem i) (hsub j)) (hj ▸ hxU)
    rw [connectedComponentIn_eq_image (xS i).property] at hh
    obtain ⟨y, hy, hxy⟩ := hh
    have hyx : y = x := Subtype.ext hxy
    change ConnectedComponents.mk (xS i) = ConnectedComponents.mk x
    exact (ConnectedComponents.coe_eq_coe'.mpr (by rwa [hyx] at hy)).symm
  let g : ConnectedComponents ↥S → I := fun c => Classical.choose (hs c)
  have hg : Function.RightInverse g f := fun c => Classical.choose_spec (hs c)
  calc
    componentCount S ≤ ENat.card I := ENat.card_le_card_of_injective hg.injective
    _ ≤ ENat.card (Fin C.pieces.length) :=
      ENat.card_le_card_of_injective (Subtype.val_injective)
    _ = _ := by simp

/-- A genuine topological bound on the intersection of a line and a star,
including crossings, endpoint contacts, and collinear overlap. -/
theorem line_intersection_component_bound (t : StarType) (p : Placement)
    (normal : Point) (level : ℝ) (hnormal : 0 < normSq normal) :
    componentCount (affineLine normal level ∩ figure t p) ≤ ((2 * t.step : ℕ) : ℕ∞) := by
  obtain ⟨C, hC⟩ := exists_line_convex_cover t p normal level hnormal
  exact C.componentCount_le.trans (by exact_mod_cast hC)

private theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (k : ℕ)
    (h : ∀ x ∈ xs, (f x).length ≤ k) : (xs.flatMap f).length ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h₀ := h x List.mem_cons_self
    have h₁ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
    omega

theorem exists_figure_intersection_convex_cover (t u : StarType) (p q : Placement) :
    ∃ C : ConvexCover (figure t p ∩ figure u q),
      C.pieces.length ≤ t.sides * (2 * u.step) := by
  classical
  choose normal level hn hs using fun i : Fin t.sides => exists_support_line t p i.val
  choose C hC using fun i : Fin t.sides =>
    exists_line_convex_cover u q (normal i) (level i) (hn i)
  let pieces (i : Fin t.sides) := (C i).pieces.map (fun U => figureSide t p i.val ∩ U)
  let all := (List.finRange t.sides).flatMap pieces
  refine ⟨⟨all, ?_, ?_⟩, ?_⟩
  · intro U hu
    obtain ⟨i, _, hUi⟩ := List.mem_flatMap.mp hu
    obtain ⟨V, hV, rfl⟩ := List.mem_map.mp hUi
    have hc : Convex ℝ (figureSide t p i.val) := by
      unfold figureSide
      rw [closedSegment_eq_segment]
      exact convex_segment ..
    exact hc.inter ((C i).convex V hV)
  · intro x
    constructor
    · intro hx
      obtain ⟨j, hj, hside⟩ := (figure_mem_side t p x).mp hx.1
      let i : Fin t.sides := ⟨j, hj⟩
      obtain ⟨U, hu, hxu⟩ := ((C i).covers x).mp ⟨hs i hside, hx.2⟩
      exact ⟨_, List.mem_flatMap.mpr
        ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨U, hu, rfl⟩⟩, hside, hxu⟩
    · rintro ⟨U, hu, hx⟩
      obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hu
      obtain ⟨V, hv, rfl⟩ := List.mem_map.mp hi
      exact ⟨(figure_mem_side t p x).mpr ⟨i.val, i.isLt, hx.1⟩,
        (((C i).covers x).mpr ⟨V, hv, hx.2⟩).2⟩
  · have hlen := length_flatMap_le (List.finRange t.sides) pieces (2 * u.step) (by
      intro i _
      simpa only [pieces, List.length_map] using hC i)
    simpa only [all, List.length_finRange] using hlen

/-- Sharp pairwise component upper bound for arbitrary placements. -/
theorem arbitrary_pair_component_bound (t u : StarType) (p q : Placement) :
    componentCount (figure t p ∩ figure u q) ≤ (pairBudget t u : ℕ∞) := by
  obtain ⟨C, hC⟩ := exists_figure_intersection_convex_cover t u p q
  obtain ⟨D, hD⟩ := exists_figure_intersection_convex_cover u t q p
  have h₁ := C.componentCount_le.trans (show (C.pieces.length : ℕ∞) ≤
    ((t.sides * (2 * u.step) : ℕ) : ℕ∞) by exact_mod_cast hC)
  have h₂ := D.componentCount_le.trans (show (D.pieces.length : ℕ∞) ≤
    ((u.sides * (2 * t.step) : ℕ) : ℕ∞) by exact_mod_cast hD)
  rw [inter_comm] at h₂
  unfold pairBudget
  by_cases hle : t.sides * u.step ≤ u.sides * t.step
  · rw [min_eq_left hle, show 2 * (t.sides * u.step) = t.sides * (2 * u.step) by ac_rfl]
    exact h₁
  · rw [min_eq_right (le_of_not_ge hle),
      show 2 * (u.sides * t.step) = u.sides * (2 * t.step) by ac_rfl]
    exact h₂


private theorem consecutive_sides_meet (t : StarType) (p : Placement) (i : ℕ) :
    (figureSide t p i ∩ figureSide t p (i + 1)).Nonempty := by
  by_cases hk : t.step = 1
  · refine ⟨figureVertex t p (i + 1), ?_, ?_⟩
    · unfold figureSide
      rw [closedSegment_eq_segment, hk]
      exact right_mem_segment ℝ _ _
    · unfold figureSide
      rw [closedSegment_eq_segment]
      exact left_mem_segment ℝ _ _
  let α := halfEdgeAngle t
  let θ := p.rotation + α
  let r := p.radius * Real.cos α
  let q := commonCirclePlacement t θ
  let δ := Real.pi / (t.sides : ℝ)
  let φ := θ + 2 * Real.pi * (i : ℝ) / (t.sides : ℝ)
  have hm : 0 < (t.sides : ℝ) := by exact_mod_cast t.sides_pos
  have hαl : 0 < α := halfEdgeAngle_pos t
  have hαh : α < Real.pi / 2 := halfEdgeAngle_lt t
  have hc : Real.cos α ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith only [Real.pi_pos, hαl], hαh⟩).ne'
  have hδl : 0 < δ := div_pos Real.pi_pos hm
  have hδα : δ < α := by
    have hk' : (1 : ℝ) < (t.step : ℝ) := by
      exact_mod_cast (show 1 < t.step by have := t.step_pos; omega)
    change Real.pi / (t.sides : ℝ) < Real.pi * (t.step : ℝ) / (t.sides : ℝ)
    have hh : Real.pi < Real.pi * (t.step : ℝ) := by
      simpa only [mul_one] using (mul_lt_mul_of_pos_left hk' Real.pi_pos)
    exact div_lt_div_of_pos_right hh hm
  have hδh := hδα.trans hαh
  have harg : φ + 2 * δ = θ + 2 * Real.pi * (↑(i + 1) : ℝ) / (t.sides : ℝ) := by
    push_cast
    dsimp [φ, δ]
    ring
  obtain ⟨x, hx₁, hx₂⟩ := (common_tangent_interiors_cross_iff
    (θ := φ) (δ := δ) (α := α) (β := α)
    (by linarith only [Real.pi_pos, hδl]) hδh hδl.ne' hαl hαh hαl hαh).mpr
    (by rwa [abs_of_pos hδl, min_self])
  let f (z : Point) : Point :=
    (p.center.1 + r * z.1, p.center.2 + r * z.2)
  have hfVertex (j : ℕ) : f (figureVertex t q j) = figureVertex t p j := by
    have hh : θ - α = p.rotation := by dsimp [θ]; ring
    apply Prod.ext <;> dsimp [f, q, r, commonCirclePlacement, figureVertex] <;> rw [hh]
    · dsimp only [α] at hc ⊢
      field_simp [hc]
      simp
    · dsimp only [α] at hc ⊢
      field_simp [hc]
      simp
  have hfAffine (a b : Point) (u : ℝ) :
      f (affinePoint a b u) = affinePoint (f a) (f b) u := by
    apply Prod.ext <;> dsimp [f, affinePoint] <;> ring
  have hmove (j : ℕ)
      (hx : x ∈ openSegment (figureVertex t q j) (figureVertex t q (j + t.step))) :
      f x ∈ figureSide t p j := by
    obtain ⟨u, hu, rfl⟩ := hx
    exact ⟨u, ⟨hu.1.le, hu.2.le⟩, by rw [hfAffine, hfVertex, hfVertex]⟩
  refine ⟨f x, hmove i ?_, hmove (i + 1) ?_⟩
  · rwa [show q = commonCirclePlacement t θ from rfl, commonCircle_openSide]
  · rw [show q = commonCirclePlacement t θ from rfl, commonCircle_openSide, ← harg]
    exact hx₂

/-- All placements of a regular star figure have a connected trace. -/
theorem figure_isConnected (t : StarType) (p : Placement) : IsConnected (figure t p) := by
  have hEq : figure t p = ⋃ i ∈ Iio t.sides, figureSide t p i := by
    ext x
    rw [figure_mem_side, mem_iUnion₂]
    constructor <;> rintro ⟨i, hi, hx⟩ <;> exact ⟨i, hi, hx⟩
  rw [hEq]
  apply IsConnected.biUnion_of_chain ⟨0, t.sides_pos⟩ ordConnected_Iio
  · intro i _
    unfold figureSide
    rw [closedSegment_eq_segment]
    exact (convex_segment ..).isConnected ⟨_, left_mem_segment ℝ _ _⟩
  · intro i _ _
    exact consecutive_sides_meet t p i

/-- The common tangent construction has a connected trace for every
nonempty collection. Each pair of figures meets in an actual open side
intersection. -/
theorem extremal_drawing_connected {types : List StarType} (h : 0 < types.length) :
    IsConnected (drawing types (extremalPlacement types)) := by
  classical
  let _ : Nonempty (Fin types.length) := ⟨⟨0, h⟩⟩
  unfold drawing
  apply IsConnected.iUnion_of_reflTransGen (fun i => figure_isConnected _ _)
  intro i j
  by_cases he : i = j
  · subst j
    exact .refl
  · apply Relation.ReflTransGen.single
    have hpos : 0 < properSidePairCount types i j := by
      rw [real_mixed_pair_count types i j he, pairBudget]
      exact Nat.mul_pos (by decide) (lt_min
        (Nat.mul_pos (types.get i).sides_pos (types.get j).step_pos)
        (Nat.mul_pos (types.get j).sides_pos (types.get i).step_pos))
    unfold properSidePairCount at hpos
    by_contra hempty
    have hz :
        ((List.range (types.get i).sides).map (fun a =>
          (List.range (types.get j).sides).countP (fun b => decide
            (∃ x : Point, x ∈ placedOpenSide types i a ∧ x ∈ placedOpenSide types j b)))).sum = 0 := by
      have hmap : ((List.range (types.get i).sides).map (fun a =>
          (List.range (types.get j).sides).countP (fun b => decide
            (∃ x : Point, x ∈ placedOpenSide types i a ∧ x ∈ placedOpenSide types j b)))) =
          (List.range (types.get i).sides).map (fun _ => 0) := by
        apply List.map_congr_left
        intro a ha
        apply List.countP_eq_zero.mpr
        intro b hb
        simp only [decide_eq_true_eq]
        rintro ⟨x, hx, hy⟩
        apply hempty
        refine ⟨x, (figure_mem_side _ _ _).mpr ⟨a, List.mem_range.mp ha, ?_⟩,
          (figure_mem_side _ _ _).mpr ⟨b, List.mem_range.mp hb, ?_⟩⟩
        · obtain ⟨u, hu, heq⟩ := hx
          exact ⟨u, ⟨hu.1.le, hu.2.le⟩, heq⟩
        · obtain ⟨u, hu, heq⟩ := hy
          exact ⟨u, ⟨hu.1.le, hu.2.le⟩, heq⟩
      rw [hmap]
      simp
    exact hpos.ne' hz


/-- A side of the construction, including its figure and its local index. -/
abbrev PlacedSideIndex (types : List StarType) :=
  Σ i : Fin types.length, Fin (types.get i).sides

noncomputable def extremalSide (types : List StarType) (i : PlacedSideIndex types) :
    Set Point :=
  figureSide (types.get i.1) (extremalPlacement types i.1) i.2.val

def normalTick (types : List StarType) (i : PlacedSideIndex types) : ℕ :=
  i.1.val + familySpacing types i.1 * i.2.val

private theorem normalTick_injective (types : List StarType) :
    Function.Injective (normalTick types) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  by_cases h : i = j
  · subst j
    unfold normalTick at he
    have ht := Nat.add_left_cancel he
    have hval := Nat.eq_of_mul_eq_mul_left (family_spacing_pos types i) ht
    have hh : a = b := Fin.ext hval
    cases hh
    rfl
  · have hh := (family_normals_avoid_alignment types i j h a b).1
    exact False.elim (hh (by
      change i.val + familySpacing types i * a.val =
        j.val + familySpacing types j * b.val at he
      rw [he]
      simp [angleDistance]))

noncomputable def extremalNormal (types : List StarType) (i : PlacedSideIndex types) : Point :=
  polar (tickAngle (familyPeriod types) (normalTick types i))

theorem extremalNormal_injective (types : List StarType) :
    Function.Injective (extremalNormal types) := by
  intro i j h
  have hp : (0 : ℝ) < familyPeriod types := by
    exact_mod_cast (family_period_pos types i.1)
  have ha (k : PlacedSideIndex types) : 0 ≤ tickAngle (familyPeriod types) (normalTick types k) ∧
      tickAngle (familyPeriod types) (normalTick types k) < 2 * Real.pi := by
    have ht : (normalTick types k : ℝ) < familyPeriod types := by
      exact_mod_cast (family_side_tick_lt types k.1 k.2)
    constructor
    · unfold tickAngle
      positivity
    · unfold tickAngle
      exact (div_lt_iff₀ hp).mpr (mul_lt_mul_of_pos_left ht (by positivity))
  have hθ := polar_eq_of_same_turn
    (by linarith only [(ha i).1, (ha j).2]) (by linarith only [(ha i).2, (ha j).1]) h
  unfold tickAngle at hθ
  have hh := (div_left_inj' hp.ne').mp hθ
  have hh' := mul_left_cancel₀ (show 2 * Real.pi ≠ 0 by positivity) hh
  exact normalTick_injective types (by exact_mod_cast hh')

theorem extremalSide_on_tangent (types : List StarType) (i : PlacedSideIndex types)
    {x : Point} (hx : x ∈ extremalSide types i) : dot x (extremalNormal types i) = 1 := by
  have he : tickAngle (familyPeriod types) (normalTick types i) =
      tickAngle (familyPeriod types) i.1.val +
        2 * Real.pi * (i.2.val : ℝ) / ((types.get i.1).sides : ℝ) := by
    have hp : (familySpacing types i.1 : ℝ) * ((types.get i.1).sides : ℝ) =
        (familyPeriod types : ℝ) := by exact_mod_cast (family_spacing_mul_period types i.1)
    have hs : (familySpacing types i.1 : ℝ) ≠ 0 := by
      exact_mod_cast (family_spacing_pos types i.1).ne'
    have hm : ((types.get i.1).sides : ℝ) ≠ 0 := by
      exact_mod_cast (types.get i.1).sides_pos.ne'
    unfold tickAngle normalTick
    rw [Nat.cast_add, Nat.cast_mul, ← hp]
    field_simp
  unfold extremalSide figureSide extremalPlacement at hx
  rw [commonCircle_side] at hx
  unfold extremalNormal
  rw [he]
  have hdot := hx.1
  change dot (polar (tickAngle (familyPeriod types) i.1.val +
    2 * Real.pi * (i.2.val : ℝ) / ((types.get i.1).sides : ℝ))) x = 1 at hdot
  unfold dot at hdot ⊢
  linarith only [hdot]

/-- No three distinct sides of the actual extremal drawing meet, including
endpoints. -/
theorem extremal_at_most_two_incident_sides (types : List StarType)
    (i j k : PlacedSideIndex types) {x : Point} (hi : x ∈ extremalSide types i)
    (hj : x ∈ extremalSide types j) (hk : x ∈ extremalSide types k)
    (hij : i ≠ j) (hik : i ≠ k) : j = k := by
  let N := extremalNormal types
  have hunit (a : PlacedSideIndex types) : normSq (N a) = 1 := normSq_polar _
  apply extremalNormal_injective types
  exact at_most_two_unit_tangents x (N i) (N j) (N k) (hunit _)
    (hunit _) (hunit _) (extremalSide_on_tangent _ _ hi)
    (extremalSide_on_tangent _ _ hj) (extremalSide_on_tangent _ _ hk)
    ((extremalNormal_injective types).ne hij) ((extremalNormal_injective types).ne hik)


end StarRegions
