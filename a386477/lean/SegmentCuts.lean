import LineCuts
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Removing a straight segment from an open region

The horizontal case supplies the local component bound and the free-endpoint
case. The proof uses two open strips whose width varies continuously with
the distance to the complement of the region.
-/

namespace StarRegions

open Set
open scoped ENat

local instance : LocallyConnectedSpace Point :=
  locallyConnectedSpace_iff_subsets_isOpen_isConnected.mpr (by
    intro x U hU
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
    have hm := Metric.mem_ball_self (x := x) hr
    refine ⟨Metric.ball x r, hsub, Metric.isOpen_ball, hm, ?_⟩
    cases x with
    | mk a b =>
      rw [← ball_prod_same, Real.ball_eq_Ioo, Real.ball_eq_Ioo]
      exact (isConnected_Ioo (by linarith only [hr])).prod (isConnected_Ioo (by linarith only [hr])))

/-- The horizontal closed unit segment. -/
def horizontalCut : Set Point :=
  {p | p.1 ∈ Icc (0 : ℝ) 1 ∧ p.2 = 0}

theorem isClosed_horizontalCut : IsClosed horizontalCut := by
  exact (isClosed_Icc.preimage continuous_fst).inter
    (isClosed_singleton.preimage continuous_snd)

private theorem isOpen_outside_two_components {U : Set Point} (hU : IsOpen U) (p q : Point) :
    IsOpen (U \ (connectedComponentIn U p ∪ connectedComponentIn U q)) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨hxU, hxNot⟩
  refine ⟨connectedComponentIn U x, ?_, hU.connectedComponentIn, mem_connectedComponentIn hxU⟩
  intro y hy
  refine ⟨connectedComponentIn_subset U x hy, ?_⟩
  intro h
  apply hxNot
  have hx := mem_connectedComponentIn hxU
  have hxy := connectedComponentIn_eq hy
  rcases h with hp | hq
  · left
    rw [connectedComponentIn_eq hp, ← hxy]
    exact hx
  · right
    rw [connectedComponentIn_eq hq, ← hxy]
    exact hx

private theorem components_exhaust_from_neighborhood {D E W : Set Point}
    (hopen : IsOpen D) (hconn : IsPreconnected D) (hclosed : IsClosed E)
    (hW : IsOpen W) (hcover : D ∩ E ⊆ W)
    {p q : Point} (hp : p ∈ D \ E)
    (hlocal : W \ E ⊆ connectedComponentIn (D \ E) p ∪ connectedComponentIn (D \ E) q) :
    D \ E ⊆ connectedComponentIn (D \ E) p ∪ connectedComponentIn (D \ E) q := by
  let U := D \ E
  let C := connectedComponentIn U p ∪ connectedComponentIn U q
  let G := C ∪ W
  let B := U \ C
  have hu : IsOpen U := hopen.sdiff hclosed
  have hg : IsOpen G := (hu.connectedComponentIn.union hu.connectedComponentIn).union hW
  have hb : IsOpen B := isOpen_outside_two_components hu _ _
  have hcover' : D ⊆ G ∪ B := by
    intro x hx
    by_cases he : x ∈ E
    · exact Or.inl (Or.inr (hcover ⟨hx, he⟩))
    · by_cases hc : x ∈ C
      · exact Or.inl (Or.inl hc)
      · exact Or.inr ⟨⟨hx, he⟩, hc⟩
  intro x hx
  by_contra hbad
  have hb' : x ∈ B := ⟨hx, hbad⟩
  have hp' : p ∈ G := Or.inl (Or.inl (mem_connectedComponentIn hp))
  obtain ⟨y, -, hyG, hyB⟩ :=
    hconn G B hg hb hcover' ⟨p, hp.1, hp'⟩ ⟨x, hx.1, hb'⟩
  exact hyB.2 (hyG.elim id (fun h => hlocal ⟨h, hyB.1.2⟩))

private theorem exists_width (D : Set Point) (hD : IsOpen D) :
    ∃ w : ℝ → ℝ, Continuous w ∧
      ∀ x : ℝ, (x, (0 : ℝ)) ∈ D →
        0 < w x ∧ ∀ y : ℝ, |y| < w x → (x, y) ∈ D := by
  by_cases hc : Dᶜ.Nonempty
  · let w (x : ℝ) := Metric.infDist ((x, (0 : ℝ)) : Point) Dᶜ
    have hw : Continuous w :=
      (Metric.continuous_infDist_pt Dᶜ).comp (continuous_id.prodMk continuous_const)
    refine ⟨w, hw, ?_⟩
    intro x hx
    have hp : 0 < w x := by
      apply (Metric.infDist_pos_iff_notMem_closure hc).mp
      rwa [hD.isClosed_compl.closure_eq, mem_compl_iff, not_not]
    refine ⟨hp, ?_⟩
    intro y hy
    by_contra h
    have hle := Metric.infDist_le_dist_of_mem (x := ((x, (0 : ℝ)) : Point))
      (show (x, y) ∈ Dᶜ from h)
    rw [dist_prod_same_left, Real.dist_eq, zero_sub, abs_neg] at hle
    exact not_lt_of_ge hle hy
  · have hD' : D = univ := by
      have he : Dᶜ = ∅ := Set.not_nonempty_iff_eq_empty.mp hc
      exact compl_injective (he.trans compl_univ.symm)
    subst D
    exact ⟨fun _ => 1, continuous_const, fun _ _ => ⟨zero_lt_one, fun _ _ => trivial⟩⟩

/-- A horizontal slit has at most two remaining components in any open
connected region containing its interior. If the region continues along
the supporting line past one of its endpoints, both components coincide. -/
theorem horizontal_cut_components {D : Set Point} {lo hi : ℝ}
    (hD : IsOpen D) (hconn : IsPreconnected D)
    (hlo : lo ≤ 0) (hhi : 1 ≤ hi)
    (haxis : ∀ x ∈ Ioo lo hi, (x, (0 : ℝ)) ∈ D)
    (hcover : ∀ p ∈ D ∩ horizontalCut, p.1 ∈ Ioo lo hi) :
    ∃ p ∈ D \ horizontalCut, ∃ q ∈ D \ horizontalCut,
      (D \ horizontalCut ⊆
        connectedComponentIn (D \ horizontalCut) p ∪
        connectedComponentIn (D \ horizontalCut) q) ∧
      ((lo < 0 ∨ 1 < hi) →
        connectedComponentIn (D \ horizontalCut) p =
        connectedComponentIn (D \ horizontalCut) q) := by
  obtain ⟨w, hw, hwD⟩ := exists_width D hD
  let U := D \ horizontalCut
  let W : Set Point := {p | p.1 ∈ Ioo lo hi ∧ |p.2| < w p.1}
  let strip (σ : ℝ) : Set Point := {p | p.1 ∈ Ioo lo hi ∧ 0 < σ * p.2 ∧ σ * p.2 < w p.1}
  have posWidth (x : ℝ) (hx : x ∈ Ioo lo hi) : 0 < w x := (hwD x (haxis x hx)).1
  have connStrip (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : IsConnected (strip σ) := by
    have hs : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
    let f : Point → Point := fun p => (p.1, σ * (p.2 * w p.1))
    have hEq : strip σ = f '' (Ioo lo hi ×ˢ Ioo (0 : ℝ) 1) := by
      ext p
      constructor
      · rintro ⟨hx, ha, hb⟩
        let τ := (σ * p.2) / w p.1
        have hp : 0 < w p.1 := posWidth _ hx
        have hτ : τ * w p.1 = σ * p.2 := div_mul_cancel₀ _ hp.ne'
        refine ⟨(p.1, τ), ⟨hx, div_pos ha hp, (div_lt_one hp).mpr hb⟩, ?_⟩
        apply Prod.ext
        · rfl
        · change σ * (τ * w p.1) = p.2
          rw [hτ, ← mul_assoc, hs, one_mul]
      · rintro ⟨p, ⟨hx, ht₁, ht₂⟩, rfl⟩
        refine ⟨hx, ?_⟩
        dsimp [f]
        rw [← mul_assoc, hs, one_mul]
        exact ⟨mul_pos ht₁ (posWidth _ hx),
          mul_lt_of_lt_one_left (posWidth _ hx) ht₂⟩
    rw [hEq]
    have hI : lo < hi := by linarith only [hlo, hhi]
    exact ((isConnected_Ioo hI).prod (isConnected_Ioo zero_lt_one)).image f
      ((continuous_fst).prodMk ((continuous_const).mul
        (continuous_snd.mul (hw.comp continuous_fst)))).continuousOn
  have subW : W ⊆ D := fun x hx => (hwD x.1 (haxis _ hx.1)).2 _ hx.2
  have subStrip (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) : strip σ ⊆ U := by
    intro p hp
    have hp' : p.1 ∈ Ioo lo hi ∧ 0 < σ * p.2 ∧ σ * p.2 < w p.1 := hp
    rcases hσ with rfl | rfl
    · simp only [one_mul] at hp'
      exact ⟨subW ⟨hp'.1, by simpa only [abs_of_pos hp'.2.1] using hp'.2.2⟩,
        fun he => hp'.2.1.ne' he.2⟩
    · simp only [neg_one_mul] at hp'
      exact ⟨subW ⟨hp'.1, by simpa only [abs_of_neg (show p.2 < 0 by linarith only [hp'.2.1])] using hp'.2.2⟩,
        fun he => by linarith only [hp'.2.1, he.2]⟩
  have hposConn := connStrip 1 (.inl rfl)
  have hnegConn := connStrip (-1) (.inr rfl)
  obtain ⟨p, hp⟩ := hposConn.nonempty
  obtain ⟨q, hq⟩ := hnegConn.nonempty
  have hpU := subStrip 1 (.inl rfl) hp
  have hqU := subStrip (-1) (.inr rfl) hq
  have hcp := hposConn.isPreconnected.subset_connectedComponentIn hp (subStrip 1 (.inl rfl))
  have hcq := hnegConn.isPreconnected.subset_connectedComponentIn hq (subStrip (-1) (.inr rfl))
  have vertical {x : ℝ} (hx : x ∈ Ioo lo hi) (hnot : x ∉ Icc (0 : ℝ) 1) :
      ∃ C : Set Point, IsConnected C ∧ C ⊆ U ∧ (x, (0 : ℝ)) ∈ C ∧
        (C ∩ strip 1).Nonempty ∧ (C ∩ strip (-1)).Nonempty := by
    let C := (fun y : ℝ => (x, y)) '' Ioo (-(w x)) (w x)
    have hwx := posWidth x hx
    refine ⟨C, (isConnected_Ioo (by linarith only [hwx])).image
      _ ((continuous_const.prodMk continuous_id).continuousOn), ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨subW ⟨hx, abs_lt.mpr hy⟩, fun h => hnot h.1⟩
    · exact ⟨0, ⟨by linarith only [hwx], hwx⟩, rfl⟩
    · refine ⟨(x, w x / 2), ⟨_, ⟨by linarith only [hwx], by linarith only [hwx]⟩, rfl⟩, ?_⟩
      exact ⟨hx, by linarith only [hwx], by linarith only [hwx]⟩
    · refine ⟨(x, -(w x / 2)), ⟨_, ⟨by linarith only [hwx], by linarith only [hwx]⟩, rfl⟩, ?_⟩
      exact ⟨hx, by linarith only [hwx], by linarith only [hwx]⟩
  have hopen : IsOpen W :=
    (isOpen_Ioo.preimage continuous_fst).inter
      (isOpen_lt continuous_snd.abs (hw.comp continuous_fst))
  refine ⟨p, hpU, q, hqU, ?_, ?_⟩
  · apply components_exhaust_from_neighborhood hD hconn isClosed_horizontalCut hopen
      (fun z hz => ⟨hcover z hz, by rw [hz.2.2, abs_zero]; exact posWidth _ (hcover z hz)⟩) hpU
    rintro ⟨x, y⟩ ⟨⟨hx, hy⟩, hcut⟩
    rcases lt_trichotomy y 0 with h | rfl | h
    · exact Or.inr (hcq ⟨hx, by linarith only [h], by simpa [abs_of_neg h] using hy⟩)
    · obtain ⟨C, hc, hcU, hz, ⟨a, ha⟩, _⟩ := vertical hx (fun h => hcut ⟨h, rfl⟩)
      have hq' := hc.isPreconnected.subset_connectedComponentIn ha.1 hcU hz
      exact Or.inl (by rw [connectedComponentIn_eq (hcp ha.2)]; exact hq')
    · exact Or.inl (hcp ⟨hx, by linarith only [h], by simpa [abs_of_pos h] using hy⟩)
  · intro h
    obtain ⟨x, hx, hn⟩ : ∃ x ∈ Ioo lo hi, x ∉ Icc (0 : ℝ) 1 := by
      rcases h with h | h
      · refine ⟨lo / 2, ⟨by linarith only [h], by linarith only [h, hhi]⟩, ?_⟩
        intro hx
        linarith only [hx.1, h]
      · refine ⟨(1 + hi) / 2, ⟨by linarith only [h, hlo], by linarith only [h]⟩, ?_⟩
        intro hx
        linarith only [hx.2, h]
    obtain ⟨C, hc, hcU, -, ⟨a, ha⟩, ⟨b, hb⟩⟩ := vertical hx hn
    have hab := hc.isPreconnected.subset_connectedComponentIn ha.1 hcU hb.1
    exact (connectedComponentIn_eq (hcp ha.2)).trans
      ((connectedComponentIn_eq hab).trans (connectedComponentIn_eq (hcq hb.2)).symm)

/-- The affine chart whose horizontal coordinates parametrize the segment
and whose vertical direction is a perpendicular. -/
noncomputable def segmentFrame (a b : Point) (hne : a ≠ b) : Point ≃ₜ Point := by
  let u := b.1 - a.1
  let v := b.2 - a.2
  let w := u ^ 2 + v ^ 2
  have hw : w ≠ 0 := by
    intro he
    have hu : u = 0 := by
      nlinarith only [he, sq_nonneg u, sq_nonneg v]
    have hv : v = 0 := by
      nlinarith only [he, sq_nonneg u, sq_nonneg v]
    exact hne (Prod.ext (sub_eq_zero.mp hu).symm (sub_eq_zero.mp hv).symm)
  let f := fun x : Point => (a.1 + u * x.1 - v * x.2, a.2 + v * x.1 + u * x.2)
  let g := fun x : Point =>
    ((u * (x.1 - a.1) + v * (x.2 - a.2)) / w,
    (u * (x.2 - a.2) - v * (x.1 - a.1)) / w)
  refine ⟨⟨f, g, ?_, ?_⟩, ?_, ?_⟩
  · intro x
    apply Prod.ext <;> dsimp [f, g] <;> field_simp [hw] <;> dsimp [w] <;> ring
  · intro x
    apply Prod.ext <;> dsimp [f, g] <;> field_simp [hw] <;> dsimp [w] <;> ring
  · unfold f
    fun_prop
  · unfold g
    fun_prop

theorem segmentFrame_axis {a b : Point} (hne : a ≠ b) (x : ℝ) :
    segmentFrame a b hne (x, 0) = affinePoint a b x := by
  apply Prod.ext <;> dsimp [segmentFrame, affinePoint] <;> ring

theorem segmentFrame_horizontalCut {a b : Point} (hne : a ≠ b) :
    segmentFrame a b hne '' horizontalCut = closedSegment a b := by
  ext p
  constructor
  · rintro ⟨⟨x, y⟩, ⟨hx, rfl⟩, rfl⟩
    exact ⟨x, hx, segmentFrame_axis hne x⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨(x, 0), ⟨hx, rfl⟩, segmentFrame_axis hne x⟩

private theorem open_axis_interval {D : Set Point} (hD : IsOpen D)
    (hv : ∀ x ∈ Ioo (0 : ℝ) 1, (x, (0 : ℝ)) ∈ D) :
    ∃ lo hi : ℝ, lo ≤ 0 ∧ 1 ≤ hi ∧
      (((0 : ℝ), (0 : ℝ)) ∈ D → lo < 0) ∧
      (((1 : ℝ), (0 : ℝ)) ∈ D → 1 < hi) ∧
      (∀ x ∈ Ioo lo hi, (x, (0 : ℝ)) ∈ D) ∧
      (∀ p ∈ D ∩ horizontalCut, p.1 ∈ Ioo lo hi) := by
  let U := (fun x : ℝ => (x, (0 : ℝ))) ⁻¹' D
  have hU : IsOpen U := hD.preimage (continuous_id.prodMk continuous_const)
  have left : ∃ lo : ℝ, lo ≤ 0 ∧ (0 ∈ U ↔ lo < 0) ∧
      (∀ x ∈ Ioo lo 0, x ∈ U) := by
    by_cases hz : 0 ∈ U
    · obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hU 0 hz
      refine ⟨-ε, by linarith only [hε], ⟨fun _ => by linarith only [hε], fun _ => hz⟩, ?_⟩
      intro x hx
      apply hB
      rw [Real.ball_zero_eq_Ioo]
      exact ⟨hx.1, hx.2.trans hε⟩
    · exact ⟨0, le_rfl, ⟨fun h => (hz h).elim, fun h => (lt_irrefl _ h).elim⟩, fun x hx => (lt_asymm hx.1 hx.2).elim⟩
  have right : ∃ hi : ℝ, 1 ≤ hi ∧ (1 ∈ U ↔ 1 < hi) ∧
      (∀ x ∈ Ioo 1 hi, x ∈ U) := by
    by_cases hz : 1 ∈ U
    · obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hU 1 hz
      refine ⟨1 + ε, by linarith only [hε], ⟨fun _ => by linarith only [hε], fun _ => hz⟩, ?_⟩
      intro x hx
      apply hB
      rw [Real.ball_eq_Ioo]
      exact ⟨by linarith only [hx.1, hε], hx.2⟩
    · exact ⟨1, le_rfl, ⟨fun h => (hz h).elim, fun h => (lt_irrefl _ h).elim⟩, fun x hx => (lt_asymm hx.1 hx.2).elim⟩
  obtain ⟨lo, hlo, hlD, hleft⟩ := left
  obtain ⟨hi, hhi, hhD, hright⟩ := right
  refine ⟨lo, hi, hlo, hhi, hlD.mp, hhD.mp, ?_, ?_⟩
  · intro x hx
    rcases lt_trichotomy x 0 with hz | hz | hz
    · exact hleft x ⟨hx.1, hz⟩
    · subst x
      exact hlD.mpr hx.1
    · rcases lt_trichotomy x 1 with ho | ho | ho
      · exact hv x ⟨hz, ho⟩
      · subst x
        exact hhD.mpr hx.2
      · exact hright x ⟨ho, hx.2⟩
  · rintro ⟨x, y⟩ ⟨hxD, hxseg, rfl⟩
    have hl : lo < x := by
      rcases lt_or_eq_of_le hxseg.1 with he | rfl
      · exact hlo.trans_lt he
      · exact hlD.mp hxD
    have hu : x < hi := by
      rcases lt_or_eq_of_le hxseg.2 with he | rfl
      · exact he.trans_le hhi
      · exact hhD.mp hxD
    exact ⟨hl, hu⟩


/-- A straight segment whose open part lies in an open region can split
it into at most two components. An endpoint inside the region connects
the two sides. -/
theorem segment_cut_components {D : Set Point} {a b : Point}
    (hab : a ≠ b) (hD : IsOpen D) (hconn : IsPreconnected D)
    (hinside : openSegment a b ⊆ D) :
    ∃ p ∈ D \ closedSegment a b, ∃ q ∈ D \ closedSegment a b,
      (D \ closedSegment a b ⊆
        connectedComponentIn (D \ closedSegment a b) p ∪
        connectedComponentIn (D \ closedSegment a b) q) ∧
      ((a ∈ D ∨ b ∈ D) →
        connectedComponentIn (D \ closedSegment a b) p =
        connectedComponentIn (D \ closedSegment a b) q) := by
  let e := segmentFrame a b hab
  let U := e ⁻¹' D
  have hU : IsOpen U := hD.preimage e.continuous
  have hEq : U = e.symm '' D := by
    ext x
    constructor
    · intro hx
      exact ⟨e x, hx, e.symm_apply_apply x⟩
    · rintro ⟨y, hy, rfl⟩
      change e (e.symm y) ∈ D
      rwa [e.apply_symm_apply]
  have hUconn : IsPreconnected U := hEq ▸ hconn.image e.symm e.symm.continuous.continuousOn
  have haxis : ∀ x ∈ Ioo (0 : ℝ) 1, (x, (0 : ℝ)) ∈ U := by
    intro x hx
    change e (x, 0) ∈ D
    exact hinside ⟨x, hx, segmentFrame_axis hab x⟩
  obtain ⟨lo, hi, hlo, hhi, hleft, hright, hA, hcov⟩ := open_axis_interval hU haxis
  obtain ⟨p, hp, q, hq, hCover, hEqual⟩ :=
    horizontal_cut_components hU hUconn hlo hhi hA hcov
  have hImg : e '' (U \ horizontalCut) = D \ closedSegment a b := by
    have hseg : e '' horizontalCut = closedSegment a b := segmentFrame_horizontalCut hab
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨hz.1, fun hp => hz.2 (by
        rw [← hseg] at hp
        obtain ⟨w, hw, he⟩ := hp
        rwa [e.injective he] at hw)⟩
    · intro hx
      refine ⟨e.symm x, ⟨?_, ?_⟩, e.apply_symm_apply x⟩
      · change e (e.symm x) ∈ D
        rw [e.apply_symm_apply]
        exact hx.1
      · intro hp
        exact hx.2 (hseg ▸ ⟨e.symm x, hp, e.apply_symm_apply x⟩)
  have compImg {x : Point} (hx : x ∈ U \ horizontalCut) :
      e '' connectedComponentIn (U \ horizontalCut) x =
        connectedComponentIn (D \ closedSegment a b) (e x) := by
    rw [e.image_connectedComponentIn hx, hImg]
  refine ⟨e p, hImg ▸ mem_image_of_mem e hp, e q, hImg ▸ mem_image_of_mem e hq, ?_, ?_⟩
  · intro x hx
    rw [← hImg] at hx
    obtain ⟨z, hz, rfl⟩ := hx
    rcases hCover hz with hl | hr
    · exact Or.inl (compImg hp ▸ mem_image_of_mem e hl)
    · exact Or.inr (compImg hq ▸ mem_image_of_mem e hr)
  · intro hend
    have he : lo < 0 ∨ 1 < hi := by
      rcases hend with ha | hb
      · left
        apply hleft
        change e (0, 0) ∈ D
        rw [segmentFrame_axis hab]
        simpa [affinePoint] using ha
      · right
        apply hright
        change e (1, 0) ∈ D
        rw [segmentFrame_axis hab]
        simpa [affinePoint] using hb
    rw [← compImg hp, ← compImg hq, hEqual he]

theorem segment_cut_free_endpoint_connected {D : Set Point} {a b : Point}
    (hab : a ≠ b) (hD : IsOpen D) (hconn : IsPreconnected D)
    (hinside : openSegment a b ⊆ D) (hend : a ∈ D ∨ b ∈ D) :
    IsConnected (D \ closedSegment a b) := by
  obtain ⟨p, hp, q, _, hcov, heq⟩ := segment_cut_components hab hD hconn hinside
  have he : D \ closedSegment a b = connectedComponentIn (D \ closedSegment a b) p := by
    apply (connectedComponentIn_subset _ _).antisymm'
    rw [← heq hend, union_self] at hcov
    exact hcov
  rw [he]
  exact isConnected_connectedComponentIn_iff.mpr hp


end StarRegions
