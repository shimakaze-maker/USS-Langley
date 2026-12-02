import Counting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Geometry of the regular star arrangement

The geometric target is stated in terms of the connected components of the
actual complement in the real plane. The local tangent lemmas do not depend
on planar Euler's formula.
-/

namespace StarRegions

open Set
open scoped ENat

abbrev Point := ℝ × ℝ

/-- A point on the unit circle at angle `θ`, measured in radians. -/
noncomputable def polar (θ : ℝ) : Point := (Real.cos θ, Real.sin θ)

def dot (p q : Point) : ℝ := p.1 * q.1 + p.2 * q.2

def perp (p : Point) : Point := (-p.2, p.1)

def normSq (p : Point) : ℝ := p.1 ^ 2 + p.2 ^ 2

private theorem dot_perp_identity (p q : Point) :
    (dot p q) ^ 2 + (dot (perp p) q) ^ 2 = normSq p * normSq q := by
  unfold dot perp normSq
  ring

private theorem dot_perp_eq_injective (p a b : Point) (hp : 0 < normSq p)
    (ha : dot p a = dot p b) (hb : dot (perp p) a = dot (perp p) b) : a = b := by
  let u : Point := (a.1 - b.1, a.2 - b.2)
  have hu₁ : dot p u = 0 := by
    unfold dot at ha
    dsimp [dot, u]
    linarith only [ha, mul_sub p.1 a.1 b.1, mul_sub p.2 a.2 b.2]
  have hu₂ : dot (perp p) u = 0 := by
    unfold dot at hb
    dsimp [dot, u]
    linarith only [hb, mul_sub (perp p).1 a.1 b.1, mul_sub (perp p).2 a.2 b.2]
  have hu := dot_perp_identity p u
  rw [hu₁, hu₂] at hu
  have hz : normSq u = 0 := (mul_eq_zero.mp (by linarith only [hu])).resolve_left (ne_of_gt hp)
  dsimp [normSq, u] at hz
  apply Prod.ext
  · nlinarith only [hz, sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]
  · nlinarith only [hz, sq_nonneg (a.1 - b.1), sq_nonneg (a.2 - b.2)]

/-- An affine line with nonzero normal contains at most two unit vectors. -/
theorem at_most_two_unit_points_on_line (p a b c : Point) (level : ℝ)
    (hp : 0 < normSq p)
    (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1)
    (hpa : dot p a = level) (hpb : dot p b = level) (hpc : dot p c = level)
    (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  have eqSq (q : Point) (hq : normSq q = 1) (h : dot p q = level) :
      (dot (perp p) q) ^ 2 = normSq p - level ^ 2 := by
    have he := dot_perp_identity p q
    rw [hq, h, mul_one] at he
    linarith only [he]
  have separated (q : Point) (h : dot p q = level) (hneq : a ≠ q) :
      dot (perp p) a ≠ dot (perp p) q :=
    fun he => hneq (dot_perp_eq_injective p a q hp (hpa.trans h.symm) he)
  have neg (q : Point) (hq : normSq q = 1) (h : dot p q = level) (hneq : a ≠ q) :
      dot (perp p) a + dot (perp p) q = 0 := by
    have heq : (dot (perp p) a) ^ 2 = (dot (perp p) q) ^ 2 :=
      (eqSq a ha hpa).trans (eqSq q hq h).symm
    have hm : (dot (perp p) a - dot (perp p) q) *
        (dot (perp p) a + dot (perp p) q) = 0 := by
      nlinarith only [heq]
    exact (mul_eq_zero.mp hm).resolve_left (sub_ne_zero.mpr (separated q h hneq))
  exact dot_perp_eq_injective p b c hp (hpb.trans hpc.symm)
    (by linarith only [neg b hb hpb hab, neg c hc hpc hac])

/-- Three distinct tangents to the unit circle cannot contain one point.
The normals are unit vectors, and `dot p a = 1` states tangency for normal `a`. -/
theorem at_most_two_unit_tangents (p a b c : Point)
    (ha : normSq a = 1) (hb : normSq b = 1) (hc : normSq c = 1)
    (hpa : dot p a = 1) (hpb : dot p b = 1) (hpc : dot p c = 1)
    (hab : a ≠ b) (hac : a ≠ c) : b = c := by
  have hp : 0 < normSq p := by
    dsimp [normSq]
    by_cases hx : p.1 = 0
    · have hy : p.2 ≠ 0 := by
        intro hz
        simp [dot, hx, hz] at hpa
      simpa [hx] using sq_pos_of_ne_zero hy
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg p.2)
  exact at_most_two_unit_points_on_line p a b c 1 hp ha hb hc hpa hpb hpc hab hac

/-- A location on the tangent with normal `polar θ`, at signed distance
`u` from the point of tangency. -/
noncomputable def tangentPoint (θ u : ℝ) : Point :=
  (Real.cos θ - u * Real.sin θ, Real.sin θ + u * Real.cos θ)

theorem tangentPoint_dot (θ u : ℝ) : dot (polar θ) (tangentPoint θ u) = 1 := by
  dsimp [dot, polar, tangentPoint]
  nlinarith only [Real.sin_sq_add_cos_sq θ]

theorem tangentPoint_signedDistance (θ u : ℝ) :
    dot (perp (polar θ)) (tangentPoint θ u) = u := by
  dsimp [perp, dot, polar, tangentPoint]
  calc
    _ = u * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, mul_one]

theorem tangentPoint_of_dot (θ : ℝ) (p : Point) (hp : dot (polar θ) p = 1) :
    p = tangentPoint θ (dot (perp (polar θ)) p) := by
  have hunit : normSq (polar θ) = 1 := by
    dsimp [normSq, polar]
    linarith only [Real.sin_sq_add_cos_sq θ]
  apply dot_perp_eq_injective (polar θ)
  · rw [hunit]
    norm_num
  · rw [hp, tangentPoint_dot]
  · rw [tangentPoint_signedDistance]

theorem tangentPoint_rotated_dot (θ δ u : ℝ) :
    dot (polar (θ + δ)) (tangentPoint θ u) = Real.cos δ + u * Real.sin δ := by
  dsimp [dot, polar, tangentPoint]
  rw [Real.cos_add, Real.sin_add]
  calc
    _ = (Real.sin θ ^ 2 + Real.cos θ ^ 2) *
      (Real.cos δ + u * Real.sin δ) := by ring
    _ = _ := by rw [Real.sin_sq_add_cos_sq, one_mul]

private theorem tan_double_angle_identity (δ : ℝ) (hc : Real.cos δ ≠ 0) :
    Real.cos (2 * δ) + Real.tan δ * Real.sin (2 * δ) = 1 := by
  rw [Real.cos_two_mul, Real.sin_two_mul, Real.tan_eq_sin_div_cos]
  field_simp
  nlinarith only [Real.sin_sq_add_cos_sq δ]

/-- Two nonparallel tangents at signed angular difference `2δ) intersect
at signed distance `tan δ` from the first point of tangency. -/
theorem tangent_intersection_coordinate {θ δ : ℝ}
    (δlo : -(Real.pi / 2) < δ) (δhi : δ < Real.pi / 2) (δne : δ ≠ 0) :
    ∀ p : Point, (dot (polar θ) p = 1 ∧ dot (polar (θ + 2 * δ)) p = 1) ↔
      p = tangentPoint θ (Real.tan δ) := by
  intro p
  have hc := ne_of_gt (Real.cos_pos_of_mem_Ioo ⟨δlo, δhi⟩)
  have hs : Real.sin (2 * δ) ≠ 0 := by
    rcases lt_or_gt_of_ne δne with hn | hp
    · exact ne_of_lt (Real.sin_neg_of_neg_of_neg_pi_lt (by linarith only [hn])
        (by linarith only [δlo]))
    · exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by linarith only [hp])
        (by linarith only [δhi]))
  constructor
  · rintro ⟨hp, hq⟩
    let u := dot (perp (polar θ)) p
    have hu : p = tangentPoint θ u := tangentPoint_of_dot θ p hp
    rw [hu, tangentPoint_rotated_dot] at hq
    have ht := tan_double_angle_identity δ hc
    have hm : (u - Real.tan δ) * Real.sin (2 * δ) = 0 := by
      nlinarith only [hq, ht]
    have he := sub_eq_zero.mp ((mul_eq_zero.mp hm).resolve_right hs)
    simpa only [he] using hu
  · rintro rfl
    exact ⟨tangentPoint_dot θ _, by
      rw [tangentPoint_rotated_dot, tan_double_angle_identity δ hc]⟩

/-- A tangent segment with half-length `r`. The absolute value of the second
coordinate is its distance along the tangent from the point of contact. -/
noncomputable def tangentSegment (θ r : ℝ) : Set Point :=
  {p | dot (polar θ) p = 1 ∧ |dot (perp (polar θ)) p| ≤ r}

noncomputable def openTangentSegment (θ r : ℝ) : Set Point :=
  {p | dot (polar θ) p = 1 ∧ |dot (perp (polar θ)) p| < r}

private theorem tangent_pair_distances {θ δ : ℝ}
    (δlo : -(Real.pi / 2) < δ) (δhi : δ < Real.pi / 2) (δne : δ ≠ 0)
    {p : Point} (hp : dot (polar θ) p = 1) (hq : dot (polar (θ + 2 * δ)) p = 1) :
    dot (perp (polar θ)) p = Real.tan δ ∧
      dot (perp (polar (θ + 2 * δ))) p = -Real.tan δ := by
  have h₁ := (tangent_intersection_coordinate δlo δhi δne p).mp ⟨hp, hq⟩
  have h₂ := (tangent_intersection_coordinate (θ := θ + 2 * δ) (δ := -δ)
    (by linarith only [δhi]) (by linarith only [δlo]) (neg_ne_zero.mpr δne) p).mp
  have he : (θ + 2 * δ) + 2 * -δ = θ := by ring
  rw [he] at h₂
  exact ⟨by rw [h₁, tangentPoint_signedDistance],
    by rw [h₂ ⟨hq, hp⟩, tangentPoint_signedDistance, Real.tan_neg]⟩

private theorem tan_abs_of_small {δ : ℝ}
    (δlo : -(Real.pi / 2) < δ) (δhi : δ < Real.pi / 2) :
    |Real.tan δ| = Real.tan |δ| := by
  by_cases hn : 0 ≤ δ
  · rw [abs_of_nonneg hn,
      abs_of_nonneg (Real.tan_nonneg_of_nonneg_of_le_pi_div_two hn δhi.le)]
  · rw [abs_of_neg (lt_of_not_ge hn), Real.tan_neg,
      abs_of_neg (Real.tan_neg_of_neg_of_pi_div_two_lt (lt_of_not_ge hn) δlo)]

/-- The crossing criterion for two segments tangent to one circle. The
criterion is strict because the segments' endpoints are excluded. -/
theorem common_tangent_interiors_cross_iff {θ δ α β : ℝ}
    (δlo : -(Real.pi / 2) < δ) (δhi : δ < Real.pi / 2) (δne : δ ≠ 0)
    (αpos : 0 < α) (αhi : α < Real.pi / 2)
    (βpos : 0 < β) (βhi : β < Real.pi / 2) :
    (∃ p : Point, p ∈ openTangentSegment θ (Real.tan α) ∧
      p ∈ openTangentSegment (θ + 2 * δ) (Real.tan β)) ↔ |δ| < min α β := by
  let u := tangentPoint θ (Real.tan δ)
  have hlines : dot (polar θ) u = 1 ∧ dot (polar (θ + 2 * δ)) u = 1 :=
    (tangent_intersection_coordinate δlo δhi δne u).mpr rfl
  have hδ : |δ| ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨lt_of_lt_of_le (by linarith only [Real.pi_pos]) (abs_nonneg δ),
      abs_lt.mpr ⟨δlo, δhi⟩⟩
  have hα : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith only [αpos, Real.pi_pos], αhi⟩
  have hβ : β ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith only [βpos, Real.pi_pos], βhi⟩
  have ha := Real.strictMonoOn_tan.lt_iff_lt hδ hα
  have hb := Real.strictMonoOn_tan.lt_iff_lt hδ hβ
  constructor
  · rintro ⟨p, ⟨hp, hu⟩, ⟨hq, hv⟩⟩
    have h := tangent_pair_distances δlo δhi δne hp hq
    rw [h.1, tan_abs_of_small δlo δhi] at hu
    rw [h.2, abs_neg, tan_abs_of_small δlo δhi] at hv
    exact lt_min (ha.mp hu) (hb.mp hv)
  · intro h
    have hδa := ha.mpr (lt_of_lt_of_le h (min_le_left _ _))
    have hδb := hb.mpr (lt_of_lt_of_le h (min_le_right _ _))
    have hdist := tangent_pair_distances δlo δhi δne hlines.1 hlines.2
    rw [← tan_abs_of_small δlo δhi] at hδa hδb
    exact ⟨u, ⟨hlines.1, hdist.1 ▸ hδa⟩,
      ⟨hlines.2, by rw [hdist.2, abs_neg]; exact hδb⟩⟩

/-- Convert an integer tick in a full turn of length `P` to radians. -/
noncomputable def tickAngle (P a : ℕ) : ℝ :=
  2 * Real.pi * (a : ℝ) / (P : ℝ)

private theorem polar_full_turn (θ : ℝ) : polar (θ + 2 * Real.pi) = polar θ := by
  simp [polar, Real.cos_add_two_pi, Real.sin_add_two_pi]

private theorem openTangent_full_turn (θ r : ℝ) :
    openTangentSegment (θ + 2 * Real.pi) r = openTangentSegment θ r := by
  unfold openTangentSegment
  rw [polar_full_turn]

private theorem opposite_tangents_disjoint (θ r s : ℝ) :
    ¬ ∃ p : Point, p ∈ openTangentSegment θ r ∧
      p ∈ openTangentSegment (θ + Real.pi) s := by
  rintro ⟨p, ⟨h₁, _⟩, ⟨h₂, _⟩⟩
  dsimp [dot, polar] at h₁ h₂
  rw [Real.cos_add_pi, Real.sin_add_pi] at h₂
  linarith only [h₁, h₂]

private theorem tick_distance_of_lt {P a b : ℕ} (hab : a < b) (hb : b < P) :
    angleDistance P a b = min (b - a) (P - (b - a)) := by
  have hd : P + a - b < P := by omega
  unfold angleDistance
  rw [Nat.mod_eq_of_lt hd]
  dsimp only
  omega

private theorem tick_interiors_cross_of_lt {P a b k l : ℕ} (hab : a < b) (hb : b < P)
    (hk : 0 < k) (hl : 0 < l) (hkP : 2 * k < P) (hlP : 2 * l < P) :
    (∃ p : Point, p ∈ openTangentSegment (tickAngle P a) (Real.tan (Real.pi * k / P)) ∧
      p ∈ openTangentSegment (tickAngle P b) (Real.tan (Real.pi * l / P))) ↔
      angleDistance P a b < min k l := by
  have hP : 0 < (P : ℝ) := by exact_mod_cast (show 0 < P by omega)
  let d := b - a
  have hd : 0 < d := by dsimp [d]; omega
  have hdP : d < P := by dsimp [d]; omega
  have hab' : (a : ℝ) + (d : ℝ) = (b : ℝ) := by
    exact_mod_cast (show a + d = b by dsimp [d]; omega)
  let angle (z : ℕ) : ℝ := Real.pi * (z : ℝ) / (P : ℝ)
  have angle_pos (z : ℕ) (hz : 0 < z) : 0 < angle z :=
    div_pos (mul_pos Real.pi_pos (by exact_mod_cast hz)) hP
  have angle_lt (z : ℕ) (hz : 2 * z < P) : angle z < Real.pi / 2 := by
    have hzr : 2 * (z : ℝ) < P := by exact_mod_cast hz
    exact (div_lt_iff₀ hP).mpr (by nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hzr)])
  have angle_compare (q z : ℕ) : angle q < angle z ↔ q < z := by
    dsimp [angle]
    rw [div_lt_div_iff_of_pos_right hP, mul_lt_mul_iff_right₀ Real.pi_pos]
    exact_mod_cast (Iff.rfl : q < z ↔ q < z)
  have hθb : tickAngle P b = tickAngle P a + 2 * angle d := by
    unfold tickAngle
    dsimp [angle]
    rw [← hab']
    ring
  change (∃ p : Point, p ∈ openTangentSegment (tickAngle P a) (Real.tan (angle k)) ∧
    p ∈ openTangentSegment (tickAngle P b) (Real.tan (angle l))) ↔ _
  rw [tick_distance_of_lt hab hb]
  change _ ↔ min d (P - d) < min k l
  by_cases hsmall : 2 * d < P
  · rw [hθb, Nat.min_eq_left (show d ≤ P - d by omega)]
    rw [common_tangent_interiors_cross_iff (θ := tickAngle P a) (δ := angle d)
      (by linarith only [angle_pos d hd, Real.pi_pos]) (angle_lt d hsmall)
      (ne_of_gt (angle_pos d hd)) (angle_pos k hk) (angle_lt k hkP)
      (angle_pos l hl) (angle_lt l hlP)]
    rw [abs_of_pos (angle_pos d hd), lt_min_iff, lt_min_iff,
      angle_compare, angle_compare]
  · by_cases he : 2 * d = P
    · have he' : 2 * (d : ℝ) = (P : ℝ) := by exact_mod_cast he
      have hθop : tickAngle P b = tickAngle P a + Real.pi := by
        rw [hθb]
        dsimp [angle]
        congr 1
        field_simp
        nlinarith only [he']
      rw [hθop]
      have hno := opposite_tangents_disjoint (tickAngle P a) (Real.tan (angle k)) (Real.tan (angle l))
      exact iff_of_false hno (by omega)
    · have hbig : 2 * (P - d) < P := by omega
      have hpos : 0 < P - d := by omega
      have hsum : angle d + angle (P - d) = Real.pi := by
        have hs : (d : ℝ) + ((P - d : ℕ) : ℝ) = (P : ℝ) := by
          exact_mod_cast (show d + (P - d) = P by omega)
        dsimp [angle]
        rw [← add_div, ← mul_add, hs, mul_div_cancel_right₀ _ (ne_of_gt hP)]
      have hθb' : tickAngle P b = (tickAngle P a + 2 * -angle (P - d)) + 2 * Real.pi := by
        rw [hθb]
        linarith only [hsum]
      rw [hθb', openTangent_full_turn, Nat.min_eq_right (show P - d ≤ d by omega)]
      rw [common_tangent_interiors_cross_iff (θ := tickAngle P a) (δ := -angle (P - d))
        (by linarith only [angle_lt (P - d) hbig])
        (by linarith only [angle_pos (P - d) hpos, Real.pi_pos])
        (neg_ne_zero.mpr (ne_of_gt (angle_pos (P - d) hpos)))
        (angle_pos k hk) (angle_lt k hkP) (angle_pos l hl) (angle_lt l hlP)]
      rw [abs_neg, abs_of_pos (angle_pos (P - d) hpos), lt_min_iff, lt_min_iff,
        angle_compare, angle_compare]

/-- Exact tick distances characterize proper intersections of the
corresponding real tangent segments. This includes antipodal normals. -/
theorem tick_interiors_cross_iff {P a b k l : ℕ} (ha : a < P) (hb : b < P)
    (hab : a ≠ b) (hk : 0 < k) (hl : 0 < l) (hkP : 2 * k < P) (hlP : 2 * l < P) :
    (∃ p : Point, p ∈ openTangentSegment (tickAngle P a) (Real.tan (Real.pi * k / P)) ∧
      p ∈ openTangentSegment (tickAngle P b) (Real.tan (Real.pi * l / P))) ↔
      angleDistance P a b < min k l := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact tick_interiors_cross_of_lt h hb hk hl hkP hlP
  · rw [angleDistance_comm ha hb, min_comm]
    simpa only [and_comm] using tick_interiors_cross_of_lt h ha hl hk hlP hkP

/-- The affine point halfway between the endpoints when `t = 1/2`. -/
def affinePoint (p q : Point) (t : ℝ) : Point :=
  ((1 - t) * p.1 + t * q.1, (1 - t) * p.2 + t * q.2)

def closedSegment (p q : Point) : Set Point :=
  {v | ∃ t ∈ Icc (0 : ℝ) 1, v = affinePoint p q t}

def openSegment (p q : Point) : Set Point :=
  {v | ∃ t ∈ Ioo (0 : ℝ) 1, v = affinePoint p q t}

private theorem tangent_affine (θ r t : ℝ) :
    affinePoint (tangentPoint θ (-r)) (tangentPoint θ r) t =
      tangentPoint θ ((2 * t - 1) * r) := by
  apply Prod.ext <;> dsimp [affinePoint, tangentPoint] <;> ring

private theorem tangent_parameter (u r : ℝ) (hr : 0 < r) :
    (2 * ((u + r) / (2 * r)) - 1) * r = u := by
  have hr₂ : 0 < 2 * r := by linarith only [hr]
  have hex : (u + r) / (2 * r) * (2 * r) = u + r :=
    div_mul_cancel₀ _ (ne_of_gt hr₂)
  nlinarith only [hex]

theorem closedSegment_tangent_eq (θ r : ℝ) (hr : 0 < r) :
    closedSegment (tangentPoint θ (-r)) (tangentPoint θ r) = tangentSegment θ r := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [tangent_affine]
    refine ⟨tangentPoint_dot θ _, ?_⟩
    rw [tangentPoint_signedDistance]
    apply abs_le.mpr
    exact ⟨by nlinarith only [mul_nonneg ht.1 hr.le],
      by nlinarith only [mul_nonneg (sub_nonneg.mpr ht.2) hr.le]⟩
  · rintro ⟨hp, hu⟩
    let u := dot (perp (polar θ)) p
    have hlen : -r ≤ u ∧ u ≤ r := abs_le.mp hu
    have hr₂ : 0 < 2 * r := by linarith only [hr]
    refine ⟨(u + r) / (2 * r), ⟨div_nonneg (by linarith only [hlen.1]) hr₂.le,
      (div_le_one hr₂).mpr (by linarith only [hlen.2])⟩, ?_⟩
    rw [tangent_affine, tangent_parameter u r hr]
    exact tangentPoint_of_dot θ p hp

theorem openSegment_tangent_eq (θ r : ℝ) (hr : 0 < r) :
    openSegment (tangentPoint θ (-r)) (tangentPoint θ r) = openTangentSegment θ r := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [tangent_affine]
    refine ⟨tangentPoint_dot θ _, ?_⟩
    rw [tangentPoint_signedDistance]
    apply abs_lt.mpr
    exact ⟨by nlinarith only [mul_pos ht.1 hr],
      by nlinarith only [mul_pos (sub_pos.mpr ht.2) hr]⟩
  · rintro ⟨hp, hu⟩
    let u := dot (perp (polar θ)) p
    have hlen : -r < u ∧ u < r := abs_lt.mp hu
    have hr₂ : 0 < 2 * r := by linarith only [hr]
    refine ⟨(u + r) / (2 * r), ⟨div_pos (by linarith only [hlen.1]) hr₂,
      (div_lt_one hr₂).mpr (by linarith only [hlen.2])⟩, ?_⟩
    rw [tangent_affine, tangent_parameter u r hr]
    exact tangentPoint_of_dot θ p hp

/-- The center, positive circumradius and orientation of a placed figure. -/
structure Placement where
  center : Point
  radius : ℝ
  radius_pos : 0 < radius
  rotation : ℝ

noncomputable def figureVertex (type : StarType) (p : Placement) (j : Nat) : Point :=
  let angle := p.rotation + 2 * Real.pi * (j : ℝ) / (type.sides : ℝ)
  (p.center.1 + p.radius * Real.cos angle, p.center.2 + p.radius * Real.sin angle)

noncomputable def figure (type : StarType) (p : Placement) : Set Point :=
  ⋃ j : Fin type.sides, closedSegment (figureVertex type p j.val)
    (figureVertex type p (j.val + type.step))

noncomputable def drawing (types : List StarType) (p : Fin types.length → Placement) : Set Point :=
  ⋃ i : Fin types.length, figure (types.get i) (p i)

/-- Half of the angle subtended at the center by one edge. -/
noncomputable def halfEdgeAngle (t : StarType) : ℝ :=
  Real.pi * (t.step : ℝ) / (t.sides : ℝ)

theorem halfEdgeAngle_pos (t : StarType) : 0 < halfEdgeAngle t := by
  unfold halfEdgeAngle
  exact div_pos (mul_pos Real.pi_pos (by exact_mod_cast t.step_pos))
    (by exact_mod_cast t.sides_pos)

theorem halfEdgeAngle_lt (t : StarType) : halfEdgeAngle t < Real.pi / 2 := by
  have hm : 0 < (t.sides : ℝ) := by exact_mod_cast t.sides_pos
  have hk : 2 * (t.step : ℝ) < (t.sides : ℝ) := by exact_mod_cast t.step_lt_half
  unfold halfEdgeAngle
  apply (div_lt_iff₀ hm).mpr
  nlinarith only [mul_pos Real.pi_pos (sub_pos.mpr hk)]

/-- The placement with common center and support distance 1 from the center.
The orientation parameter is the angle of the first outward normal. -/
noncomputable def commonCirclePlacement (t : StarType) (θ : ℝ) : Placement where
  center := (0, 0)
  radius := 1 / Real.cos (halfEdgeAngle t)
  radius_pos := one_div_pos.mpr (Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [halfEdgeAngle_pos t, Real.pi_pos], halfEdgeAngle_lt t⟩)
  rotation := θ - halfEdgeAngle t

private theorem commonCircle_endpoints (t : StarType) (θ : ℝ) (j : Nat) :
    let φ := θ + 2 * Real.pi * (j : ℝ) / (t.sides : ℝ)
    let α := halfEdgeAngle t
    figureVertex t (commonCirclePlacement t θ) j = tangentPoint φ (-Real.tan α) ∧
    figureVertex t (commonCirclePlacement t θ) (j + t.step) = tangentPoint φ (Real.tan α) := by
  let φ := θ + 2 * Real.pi * (j : ℝ) / (t.sides : ℝ)
  let α := halfEdgeAngle t
  have hα := halfEdgeAngle_pos t
  have hlt := halfEdgeAngle_lt t
  have hc : Real.cos α ≠ 0 := ne_of_gt (Real.cos_pos_of_mem_Ioo
    ⟨by linarith only [hα, Real.pi_pos], hlt⟩)
  have hleft :
      figureVertex t (commonCirclePlacement t θ) j = tangentPoint φ (-Real.tan α) := by
    have he : θ - α + 2 * Real.pi * (j : ℝ) / (t.sides : ℝ) = φ - α := by
      dsimp [φ]
      ring
    apply Prod.ext <;> dsimp [figureVertex, commonCirclePlacement, tangentPoint]
    · rw [he, Real.cos_sub, Real.tan_eq_sin_div_cos]
      dsimp only [α] at hc ⊢
      field_simp [hc]
      ring
    · rw [he, Real.sin_sub, Real.tan_eq_sin_div_cos]
      dsimp only [α] at hc ⊢
      field_simp [hc]
      ring
  have hright :
      figureVertex t (commonCirclePlacement t θ) (j + t.step) = tangentPoint φ (Real.tan α) := by
    have he : θ - α + 2 * Real.pi * ((j + t.step : ℕ) : ℝ) / (t.sides : ℝ) = φ + α := by
      push_cast
      rw [mul_add, add_div]
      dsimp [φ, α, halfEdgeAngle]
      ring
    apply Prod.ext <;> dsimp [figureVertex, commonCirclePlacement, tangentPoint]
    · rw [he, Real.cos_add, Real.tan_eq_sin_div_cos]
      dsimp only [α] at hc ⊢
      field_simp [hc]
      ring
    · rw [he, Real.sin_add, Real.tan_eq_sin_div_cos]
      dsimp only [α] at hc ⊢
      field_simp [hc]
      ring
  exact ⟨hleft, hright⟩

/-- Each closed side of the figure in the concentric placement is a tangent segment. -/
theorem commonCircle_side (t : StarType) (θ : ℝ) (j : Nat) :
    closedSegment (figureVertex t (commonCirclePlacement t θ) j)
      (figureVertex t (commonCirclePlacement t θ) (j + t.step)) =
      tangentSegment (θ + 2 * Real.pi * (j : ℝ) / (t.sides : ℝ))
        (Real.tan (halfEdgeAngle t)) := by
  obtain ⟨hl, hr⟩ := commonCircle_endpoints t θ j
  rw [hl, hr, closedSegment_tangent_eq _ _
    (Real.tan_pos_of_pos_of_lt_pi_div_two (halfEdgeAngle_pos t) (halfEdgeAngle_lt t))]

theorem commonCircle_openSide (t : StarType) (θ : ℝ) (j : Nat) :
    openSegment (figureVertex t (commonCirclePlacement t θ) j)
      (figureVertex t (commonCirclePlacement t θ) (j + t.step)) =
      openTangentSegment (θ + 2 * Real.pi * (j : ℝ) / (t.sides : ℝ))
        (Real.tan (halfEdgeAngle t)) := by
  obtain ⟨hl, hr⟩ := commonCircle_endpoints t θ j
  rw [hl, hr, openSegment_tangent_eq _ _
    (Real.tan_pos_of_pos_of_lt_pi_div_two (halfEdgeAngle_pos t) (halfEdgeAngle_lt t))]

/-- The explicit real-plane placement, using the phases checked by the
integer angular construction. -/
noncomputable def extremalPlacement (types : List StarType) (i : Fin types.length) : Placement :=
  commonCirclePlacement (types.get i) (tickAngle (familyPeriod types) i.val)

noncomputable def placedOpenSide (types : List StarType) (i : Fin types.length) (a : ℕ) :
    Set Point :=
  let t := types.get i
  let p := extremalPlacement types i
  openSegment (figureVertex t p a) (figureVertex t p (a + t.step))

private theorem tickAngle_spacing {P s m : ℕ} (hp : s * m = P) (hs : 0 < s)
    (hm : 0 < m) (a x : ℕ) :
    tickAngle P (a + s * x) = tickAngle P a + 2 * Real.pi * (x : ℝ) / (m : ℝ) := by
  have hP : (s : ℝ) * (m : ℝ) = (P : ℝ) := by exact_mod_cast hp
  have hsr : (s : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
  have hmr : (m : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hm)
  unfold tickAngle
  rw [Nat.cast_add, Nat.cast_mul, ← hP]
  field_simp

private theorem angle_at_spacing {P s : ℕ} (t : StarType) (hp : s * t.sides = P) (hs : 0 < s) :
    halfEdgeAngle t = Real.pi * (↑(s * t.step) : ℝ) / (P : ℝ) := by
  have hP : (s : ℝ) * (t.sides : ℝ) = (P : ℝ) := by exact_mod_cast hp
  have hsr : (s : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hs)
  have hmr : (t.sides : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt t.sides_pos)
  unfold halfEdgeAngle
  rw [Nat.cast_mul, ← hP]
  field_simp

private theorem placedOpenSide_eq (types : List StarType) (i : Fin types.length) (a : ℕ) :
    placedOpenSide types i a =
      openTangentSegment (tickAngle (familyPeriod types) (i.val + familySpacing types i * a))
        (Real.tan (Real.pi * (↑(familySpacing types i * (types.get i).step) : ℝ) /
          (familyPeriod types : ℝ))) := by
  unfold placedOpenSide extremalPlacement
  rw [commonCircle_openSide,
    tickAngle_spacing (family_spacing_mul_period types i) (family_spacing_pos types i)
      (types.get i).sides_pos,
    angle_at_spacing (types.get i) (family_spacing_mul_period types i) (family_spacing_pos types i)]

private theorem family_edge_threshold_lt (types : List StarType) (i : Fin types.length) :
    2 * (familySpacing types i * (types.get i).step) < familyPeriod types := by
  calc
    _ = familySpacing types i * (2 * (types.get i).step) := by ac_rfl
    _ < familySpacing types i * (types.get i).sides :=
      Nat.mul_lt_mul_of_pos_left (types.get i).step_lt_half (family_spacing_pos types i)
    _ = _ := family_spacing_mul_period types i

/-- For two actual edges from distinct figures in the construction, the
strict tick test is equivalent to an intersection of the two open sides. -/
theorem family_proper_crossing_iff (types : List StarType)
    (i j : Fin types.length) (hne : i ≠ j)
    (a : Fin (types.get i).sides) (b : Fin (types.get j).sides) :
    (∃ p : Point, p ∈ placedOpenSide types i a.val ∧ p ∈ placedOpenSide types j b.val) ↔
      angleDistance (familyPeriod types) (i.val + familySpacing types i * a.val)
        (j.val + familySpacing types j * b.val) <
        min (familySpacing types i * (types.get i).step)
          (familySpacing types j * (types.get j).step) := by
  rw [placedOpenSide_eq, placedOpenSide_eq]
  have hneq : i.val + familySpacing types i * a.val ≠ j.val + familySpacing types j * b.val := by
    have hn := (family_normals_avoid_alignment types i j hne a b).1
    intro he
    apply hn
    rw [he]
    simp [angleDistance]
  exact tick_interiors_cross_iff (family_side_tick_lt types i a) (family_side_tick_lt types j b) hneq
    (Nat.mul_pos (family_spacing_pos types i) (types.get i).step_pos)
    (Nat.mul_pos (family_spacing_pos types j) (types.get j).step_pos)
    (family_edge_threshold_lt types i) (family_edge_threshold_lt types j)

private theorem distance_same_grid {period s m a b phase : ℕ} (hp : s * m = period) :
    angleDistance period (phase + s * a) (phase + s * b) =
      s * angleDistance m a b := by
  have hraw : period + (phase + s * a) - (phase + s * b) = s * (m + a - b) := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_add, hp]
    omega
  unfold angleDistance
  rw [hraw, ← hp, Nat.mul_mod_mul_left]
  dsimp only
  rw [← Nat.mul_sub_left_distrib]
  generalize (m + a - b) % m = r
  by_cases hr : r ≤ m - r
  · rw [Nat.min_eq_left hr, Nat.min_eq_left (Nat.mul_le_mul_left s hr)]
  · have h := Nat.le_of_lt (Nat.lt_of_not_ge hr)
    rw [Nat.min_eq_right h, Nat.min_eq_right (Nat.mul_le_mul_left s h)]

/-- The proper self-crossing criterion in one figure of the construction. -/
theorem family_self_crossing_iff (types : List StarType) (i : Fin types.length)
    (a b : Fin (types.get i).sides) (hne : a ≠ b) :
    (∃ p : Point, p ∈ placedOpenSide types i a.val ∧ p ∈ placedOpenSide types i b.val) ↔
      angleDistance (types.get i).sides a.val b.val < (types.get i).step := by
  rw [placedOpenSide_eq, placedOpenSide_eq]
  let s := familySpacing types i
  have hs : 0 < s := family_spacing_pos types i
  have hneq : i.val + s * a.val ≠ i.val + s * b.val := by
    intro he
    have hmul := Nat.add_left_cancel he
    exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_left hs hmul))
  have hp : 0 < s * (types.get i).step := Nat.mul_pos hs (types.get i).step_pos
  have hth := family_edge_threshold_lt types i
  rw [tick_interiors_cross_iff (family_side_tick_lt types i a) (family_side_tick_lt types i b)
    hneq hp hp hth hth,
    distance_same_grid (family_spacing_mul_period types i), min_self,
    Nat.mul_lt_mul_left hs]

noncomputable def properSidePairCount (types : List StarType) (i j : Fin types.length) : ℕ := by
  classical
  exact ((List.range (types.get i).sides).map (fun a =>
    (List.range (types.get j).sides).countP (fun b => decide
      (∃ p : Point, p ∈ placedOpenSide types i a ∧ p ∈ placedOpenSide types j b)))).sum

/-- The exact number of intersecting side pairs for two different figures
in the real-plane construction. -/
theorem real_mixed_pair_count (types : List StarType) (i j : Fin types.length) (hne : i ≠ j) :
    properSidePairCount types i j = pairBudget (types.get i) (types.get j) := by
  classical
  have hcount : properSidePairCount types i j =
      gridPairCount (familyPeriod types) (types.get i).sides (types.get j).sides
        (types.get i).step (types.get j).step (familySpacing types i)
        (familySpacing types j) i.val j.val := by
    unfold properSidePairCount gridPairCount
    congr 1
    apply List.map_congr_left
    intro a ha
    apply List.countP_congr
    intro b hb
    simp only [decide_eq_true_eq]
    exact family_proper_crossing_iff types i j hne
      ⟨a, List.mem_range.mp ha⟩ ⟨b, List.mem_range.mp hb⟩
  rw [hcount]
  exact family_pair_angular_count types i j hne

/-- The number of components of the actual complement. Extended cardinals
keep an infinite collection distinct from a finite one. -/
noncomputable def planeRegions (S : Set Point) : ℕ∞ :=
  ENat.card (ConnectedComponents ↥(Sᶜ))

/-- The full geometric claim from the paper. A proof of this proposition
must bound every placement and exhibit one attaining the bound. -/
def MixedPlaneMaximum (types : List StarType) : Prop :=
  IsGreatest (Set.range (fun p : Fin types.length → Placement =>
    planeRegions (drawing types p))) (predictedRegions types : ℕ∞)

/-- For identical hexagrams the geometric target is exactly the piecewise
formula from OEIS A386477, with no restriction on placements. -/
theorem hexagram_plane_target (n : ℕ) :
    MixedPlaneMaximum (List.replicate n hexagram) ↔
    IsGreatest (Set.range (fun p : Fin (List.replicate n hexagram).length → Placement =>
      planeRegions (drawing (List.replicate n hexagram) p)))
        ((if n = 0 then 1 else 12 * n * n - 6 * n + 2 : ℕ) : ℕ∞) := by
  unfold MixedPlaneMaximum
  rw [← counted_regions_eq_formula, counted_hexagrams]

theorem planeRegions_empty : planeRegions (∅ : Set Point) = 1 := by
  unfold planeRegions
  rw [Set.compl_empty]
  let _ : PreconnectedSpace ↥(Set.univ : Set Point) :=
    Subtype.preconnectedSpace isPreconnected_univ
  refine ENat.card_eq_one_iff_unique.mpr ⟨?_⟩
  exact ⟨⟨ConnectedComponents.mk ⟨(0, 0), Set.mem_univ _⟩⟩, fun p => Subsingleton.elim p _⟩

theorem mixedPlaneMaximum_empty : MixedPlaneMaximum [] := by
  have h (p : Fin ([] : List StarType).length → Placement) : drawing [] p = ∅ := by
    let _ : IsEmpty (Fin ([] : List StarType).length) := ⟨fun i => i.elim0⟩
    exact Set.iUnion_of_empty _
  let _ : Nonempty (Fin ([] : List StarType).length → Placement) :=
    ⟨fun i => i.elim0⟩
  unfold MixedPlaneMaximum
  simp only [h, planeRegions_empty, Set.range_const]
  exact isGreatest_singleton

end StarRegions
