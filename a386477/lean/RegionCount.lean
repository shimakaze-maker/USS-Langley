import SegmentCuts

/-!
# Global component counts for local cuts

An open region and the rest of the original complement form a clopen
partition. Thus cutting one region replaces only that region's count.
-/

namespace StarRegions

open Set
open scoped ENat

private noncomputable def componentsHomeomorph {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) :
    ConnectedComponents X ≃ ConnectedComponents Y :=
  (e.isQuotientMap.isCoinducing.connectedComponentsHomeomorph fun y => by
    have h : e ⁻¹' {y} = {e.symm y} := by
      ext x
      exact e.toEquiv.eq_symm_apply.symm
    rw [h]
    exact isConnected_singleton).toEquiv

theorem componentCount_connected {S : Set Point} (h : IsConnected S) :
    componentCount S = 1 := by
  have _ : ConnectedSpace ↥S := isConnected_iff_connectedSpace.mp h
  apply ENat.card_eq_one_iff_unique.mpr
  exact ⟨⟨⟨ConnectedComponents.mk ⟨h.nonempty.some, h.nonempty.some_mem⟩⟩,
    fun p => Subsingleton.elim p _⟩⟩

private theorem componentMk_eq_of_mem {S : Set Point} {p q : Point}
    (hp : p ∈ S) (hq : q ∈ S) (h : q ∈ connectedComponentIn S p) :
    ConnectedComponents.mk (⟨p, hp⟩ : S) = ConnectedComponents.mk (⟨q, hq⟩ : S) := by
  rw [connectedComponentIn_eq_image hp] at h
  obtain ⟨w, hw, he⟩ := h
  have he' : w = (⟨q, hq⟩ : S) := Subtype.ext he
  exact (ConnectedComponents.coe_eq_coe'.mpr (by rwa [he'] at hw)).symm

private theorem countAtMostTwo {S : Set Point} {p q : Point} (hp : p ∈ S) (hq : q ∈ S)
    (hcover : S ⊆ connectedComponentIn S p ∪ connectedComponentIn S q) :
    componentCount S ≤ 2 := by
  classical
  let f : Bool → ConnectedComponents ↥S :=
    fun i => if i then ConnectedComponents.mk ⟨p, hp⟩ else ConnectedComponents.mk ⟨q, hq⟩
  have hs : Function.Surjective f := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    rcases hcover x.property with h | h
    · exact ⟨true, componentMk_eq_of_mem hp x.property h⟩
    · exact ⟨false, componentMk_eq_of_mem hq x.property h⟩
  let inv (x : ConnectedComponents ↥S) := Classical.choose (hs x)
  have hinv : Function.RightInverse inv f := fun x => Classical.choose_spec (hs x)
  exact (ENat.card_le_card_of_injective hinv.injective).trans_eq (by simp)

theorem segment_cut_componentCount_le_two {D : Set Point} {a b : Point}
    (hab : a ≠ b) (hD : IsOpen D) (hconn : IsPreconnected D)
    (hinside : openSegment a b ⊆ D) :
    componentCount (D \ closedSegment a b) ≤ 2 := by
  obtain ⟨p, hp, q, hq, hcov, -⟩ := segment_cut_components hab hD hconn hinside
  exact countAtMostTwo hp hq hcov

/-- The count is additive across a disjoint union of open sets. -/
theorem componentCount_disjoint_open_union {A B : Set Point} (hA : IsOpen A) (hB : IsOpen B)
    (hdisj : Disjoint A B) : componentCount (A ∪ B) = componentCount A + componentCount B := by
  classical
  let U := A ∪ B
  let left : Set U := Subtype.val ⁻¹' A
  let right : Set U := Subtype.val ⁻¹' B
  let S : Bool → Set U := fun b => bif b then right else left
  have hcompl : leftᶜ = right := by
    ext x
    change x.val ∉ A ↔ x.val ∈ B
    constructor
    · intro hx
      exact x.property.elim (fun h => (hx h).elim) id
    · intro hx hb
      exact Set.disjoint_left.mp hdisj hb hx
  have hopen₁ : IsOpen left := hA.preimage continuous_subtype_val
  have hopen₂ : IsOpen right := hB.preimage continuous_subtype_val
  have hcl (b : Bool) : IsClopen (S b) := by
    cases b
    · refine ⟨?_, hopen₁⟩
      change IsClosed left
      rw [← compl_compl left, hcompl]
      exact hopen₂.isClosed_compl
    · refine ⟨?_, hopen₂⟩
      change IsClosed right
      rw [← hcompl]
      exact hopen₁.isClosed_compl
  have hpair : Pairwise (Function.onFun Disjoint S) := by
    intro a b ha
    cases a <;> cases b
    · exact (ha rfl).elim
    · exact Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hdisj hx hy)
    · exact Set.disjoint_left.mpr (fun _ hx hy => Set.disjoint_left.mp hdisj hy hx)
    · exact (ha rfl).elim
  have hUnion : ⋃ b, S b = univ := by
    ext x
    simp only [mem_univ, iff_true, mem_iUnion]
    rcases x.property with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  let e := ConnectedComponents.equivOfIsClopen hcl hpair hUnion
  let eA : left ≃ₜ A := (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
    (Subtype.val : U → Point)).homeomorphOfSubsetRange (by
      intro x hx
      exact ⟨⟨x, Or.inl hx⟩, rfl⟩)
  let eB : right ≃ₜ B := (Topology.IsEmbedding.subtypeVal : Topology.IsEmbedding
    (Subtype.val : U → Point)).homeomorphOfSubsetRange (by
      intro x hx
      exact ⟨⟨x, Or.inr hx⟩, rfl⟩)
  let es :
      (Σ b, ConnectedComponents ↥(S b)) ≃
        (Σ b, bif b then ConnectedComponents ↥B else ConnectedComponents ↥A) :=
    Equiv.sigmaCongrRight (fun b => by
      cases b
      · exact componentsHomeomorph eA
      · exact componentsHomeomorph eB)
  have he := ENat.card_congr (e.trans (es.trans
    (Equiv.sumEquivSigmaBool (ConnectedComponents ↥A) (ConnectedComponents ↥B)).symm))
  exact he.trans (ENat.card_sum _ _)

theorem isClosed_closedSegment (a b : Point) : IsClosed (closedSegment a b) := by
  have h : closedSegment a b = (affinePoint a b) '' Icc (0 : ℝ) 1 := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨t, ht, rfl⟩
  rw [h]
  exact (isCompact_Icc.image (by unfold affinePoint; fun_prop)).isClosed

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

private theorem isOpen_except_component {U : Set Point} (hU : IsOpen U) (z : Point) :
    IsOpen (U \ connectedComponentIn U z) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨hx, hxn⟩
  refine ⟨_, ?_, hU.connectedComponentIn, mem_connectedComponentIn hx⟩
  intro y hy
  refine ⟨connectedComponentIn_subset U x hy, ?_⟩
  intro h
  apply hxn
  rw [connectedComponentIn_eq h, ← connectedComponentIn_eq hy]
  exact mem_connectedComponentIn hx

/-- Replacing one component by the pieces cut out of it gives the exact
global count once the local count is known. -/
theorem componentCount_remove_segment_in_component {U : Set Point} {a b z : Point}
    (hU : IsOpen U) (hz : z ∈ U)
    (hlocal : U ∩ closedSegment a b ⊆ connectedComponentIn U z) :
    componentCount (U \ closedSegment a b) + 1 =
      componentCount U + componentCount (connectedComponentIn U z \ closedSegment a b) := by
  let D := connectedComponentIn U z
  let R := U \ D
  let E := closedSegment a b
  have hD : IsOpen D := hU.connectedComponentIn
  have hR : IsOpen R := isOpen_except_component hU z
  have hsub : D ⊆ U := connectedComponentIn_subset U z
  have h₀ : D ∪ R = U := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact hsub hx
      · exact hx.1
    · intro hx
      by_cases hd : x ∈ D
      · exact Or.inl hd
      · exact Or.inr ⟨hx, hd⟩
  have h₁ : (D \ E) ∪ R = U \ E := by
    ext x
    constructor
    · rintro (⟨hx, he⟩ | ⟨hx, hnd⟩)
      · exact ⟨hsub hx, he⟩
      · exact ⟨hx, fun h => hnd (hlocal ⟨hx, h⟩)⟩
    · rintro ⟨hx, hxe⟩
      by_cases hd : x ∈ D
      · exact Or.inl ⟨hd, hxe⟩
      · exact Or.inr ⟨hx, hd⟩
  have hcc := componentCount_connected (isConnected_connectedComponentIn_iff.mpr hz)
  have hnew := componentCount_disjoint_open_union (hD.sdiff (isClosed_closedSegment a b)) hR
    (Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx.1) : Disjoint (D \ E) R)
  have hold := componentCount_disjoint_open_union hD hR
    (Set.disjoint_left.mpr (fun _ hx hy => hy.2 hx) : Disjoint D R)
  rw [h₀] at hold
  rw [h₁] at hnew
  change componentCount (U \ E) + 1 = componentCount U + componentCount (D \ E)
  rw [hnew, hold, hcc]
  ac_rfl

/-- If both sides of a segment meet an open separation of the local
complement, the local component count is exactly two. A Jordan curve
formed by the segment and a preexisting arc supplies this separation. -/
theorem segment_cut_exactly_two_of_open_separation {D A B : Set Point} {a b : Point}
    (hab : a ≠ b) (hD : IsOpen D) (hconn : IsPreconnected D) (hinside : openSegment a b ⊆ D)
    (hA : IsOpen A) (hB : IsOpen B) (hdisj : Disjoint A B)
    (hcover : D \ closedSegment a b ⊆ A ∪ B)
    (hne₁ : ((D \ closedSegment a b) ∩ A).Nonempty)
    (hne₂ : ((D \ closedSegment a b) ∩ B).Nonempty) :
    componentCount (D \ closedSegment a b) = 2 := by
  let U := D \ closedSegment a b
  have hU : IsOpen U := hD.sdiff (isClosed_closedSegment a b)
  have heq : U = U ∩ A ∪ U ∩ B := by
    ext x
    constructor
    · intro hx
      exact (hcover hx).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
    · rintro (h | h)
      exacts [h.1, h.1]
  have h₁ : 1 ≤ componentCount (U ∩ A) :=
    (ENat.one_le_card_iff_nonempty _).mpr (by
      obtain ⟨x, hx⟩ := hne₁
      exact ⟨ConnectedComponents.mk ⟨x, hx⟩⟩)
  have h₂ : 1 ≤ componentCount (U ∩ B) :=
    (ENat.one_le_card_iff_nonempty _).mpr (by
      obtain ⟨x, hx⟩ := hne₂
      exact ⟨ConnectedComponents.mk ⟨x, hx⟩⟩)
  apply (segment_cut_componentCount_le_two hab hD hconn hinside).antisymm
  change 2 ≤ componentCount U
  have hadd : componentCount U = componentCount (U ∩ A) + componentCount (U ∩ B) :=
    (congrArg componentCount heq).trans
      (componentCount_disjoint_open_union (hU.inter hA) (hU.inter hB)
        (Set.disjoint_left.mpr fun _ hx hy => Set.disjoint_left.mp hdisj hx.2 hy.2))
  rw [hadd]
  exact (show (2 : ℕ∞) = 1 + 1 by norm_num) ▸ add_le_add h₁ h₂


theorem componentCount_remove_segment_of_free_endpoint {U : Set Point} {a b z : Point}
    (hab : a ≠ b) (hU : IsOpen U) (hz : z ∈ U)
    (hlocal : U ∩ closedSegment a b ⊆ connectedComponentIn U z)
    (hinside : openSegment a b ⊆ connectedComponentIn U z)
    (hend : a ∈ connectedComponentIn U z ∨ b ∈ connectedComponentIn U z) :
    componentCount (U \ closedSegment a b) = componentCount U := by
  have hc := componentCount_connected
    (segment_cut_free_endpoint_connected hab hU.connectedComponentIn
      isPreconnected_connectedComponentIn hinside hend)
  have h := componentCount_remove_segment_in_component hU hz hlocal
  rw [hc] at h
  exact ENat.add_left_injective_of_ne_top (n := 1) (by simp) h

theorem componentCount_remove_segment_of_split {U : Set Point} {a b z : Point}
    (hU : IsOpen U) (hz : z ∈ U)
    (hlocal : U ∩ closedSegment a b ⊆ connectedComponentIn U z)
    (hsplit : componentCount (connectedComponentIn U z \ closedSegment a b) = 2) :
    componentCount (U \ closedSegment a b) = componentCount U + 1 := by
  have h := componentCount_remove_segment_in_component hU hz hlocal
  rw [hsplit, show (2 : ℕ∞) = 1 + 1 by norm_num, ← add_assoc] at h
  exact ENat.add_left_injective_of_ne_top (n := 1) (by simp) h

/-- The component count of an intersection of two indexed figures in a
placement. The default is used only outside the valid index range. -/
noncomputable def actualPairComponents (types : List StarType)
    (p : Fin types.length → Placement) (ij : ℕ × ℕ) : ℕ :=
  if hi : ij.1 < types.length then
    if hj : ij.2 < types.length then
      (componentCount (figure (types.get ⟨ij.1, hi⟩) (p ⟨ij.1, hi⟩) ∩
        figure (types.get ⟨ij.2, hj⟩) (p ⟨ij.2, hj⟩))).toNat
    else 0
  else 0

/-- The exact outstanding upper-bound inequality from the Euler
subdivision argument. It refers to the real drawing and all of its
intersection components. -/
def EulerRegionBound (types : List StarType) (p : Fin types.length → Placement) : Prop :=
  planeRegions (drawing types p) ≤
    ((1 + (componentCount (drawing types p)).toNat +
      ((List.range types.length).map (selfBudgetAt types)).sum +
      ((indexPairs types.length).map (actualPairComponents types p)).sum : ℕ) : ℕ∞)

/-- All pairwise geometric and disconnected-component estimates in the
upper-bound proof follow in Lean from the remaining Euler inequality. -/
theorem plane_upper_of_euler_bound (types : List StarType) (hn : 0 < types.length)
    (p : Fin types.length → Placement) (heuler : EulerRegionBound types p) :
    planeRegions (drawing types p) ≤ (predictedRegions types : ℕ∞) := by
  classical
  let D := drawing types p
  let S (i : Fin types.length) := figure (types.get i) (p i)
  have hS (i : Fin types.length) : IsConnected (S i) := figure_isConnected _ _
  have hsub (i : Fin types.length) : S i ⊆ D := subset_iUnion _ i
  let base (i : Fin types.length) : Point := (hS i).nonempty.some
  have hbase (i : Fin types.length) : base i ∈ S i := (hS i).nonempty.some_mem
  let cMap (i : Fin types.length) : ConnectedComponents ↥D :=
    ConnectedComponents.mk ⟨base i, hsub i (hbase i)⟩
  have hit (i : Fin types.length) {x : Point} (hx : x ∈ S i) :
      cMap i = ConnectedComponents.mk ⟨x, hsub i hx⟩ := by
    apply componentMk_eq_of_mem
    exact (hS i).isPreconnected.subset_connectedComponentIn (hbase i) (hsub i) hx
  have hsurj : Function.Surjective cMap := by
    intro c
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨i, hi⟩ := mem_iUnion.mp x.property
    exact ⟨i, hit i hi⟩
  let _ : Fintype (ConnectedComponents ↥D) := Fintype.ofSurjective cMap hsurj
  let c := Fintype.card (ConnectedComponents ↥D)
  have hc : componentCount D = (c : ℕ∞) := ENat.card_eq_coe_fintype_card
  let e : ConnectedComponents ↥D ≃ Fin c := Fintype.equivFin _
  let label (i : ℕ) : ℕ := if h : i < types.length then (e (cMap ⟨i, h⟩)).val else 0
  have hlabel (i : ℕ) (hi : i < types.length) : label i = (e (cMap ⟨i, hi⟩)).val := by
    simp only [label, dif_pos hi]
  have hlabel_lt (i : ℕ) (hi : i < types.length) : label i < c := by
    rw [hlabel i hi]
    exact Fin.isLt _
  have hlabel_surj (k : ℕ) (hk : k < c) : ∃ i < types.length, label i = k := by
    obtain ⟨i, hi⟩ := hsurj (e.symm ⟨k, hk⟩)
    exact ⟨i.val, i.isLt, by rw [hlabel i.val i.isLt, hi, e.apply_symm_apply]⟩
  have hbound : ∀ ij ∈ indexPairs types.length,
      actualPairComponents types p ij ≤ pairBudgetAt types ij := by
    rintro ⟨i, j⟩ hij
    obtain ⟨hlt, hj⟩ := mem_indexPairs.mp hij
    have hi := hlt.trans hj
    have hp := arbitrary_pair_component_bound (types.get ⟨i, hi⟩) (types.get ⟨j, hj⟩)
      (p ⟨i, hi⟩) (p ⟨j, hj⟩)
    have hp' := ENat.toNat_le_toNat hp (by simp)
    simpa only [actualPairComponents, pairBudgetAt, Prod.fst, Prod.snd, dif_pos hi,
      dif_pos hj, List.getElem?_eq_getElem, hi, hj, Option.elim_some, List.get_eq_getElem,
      dif_pos True.intro, ENat.toNat_natCast] using hp'
  have hzero : ∀ ij ∈ indexPairs types.length,
      label ij.1 ≠ label ij.2 → actualPairComponents types p ij = 0 := by
    rintro ⟨i, j⟩ hij hne
    obtain ⟨hlt, hj⟩ := mem_indexPairs.mp hij
    have hi := hlt.trans hj
    let I : Fin types.length := ⟨i, hi⟩
    let J : Fin types.length := ⟨j, hj⟩
    have he : S I ∩ S J = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro x ⟨hx, hy⟩
      apply hne
      have heq := (hit I hx).trans (hit J hy).symm
      change label i = label j
      rw [hlabel i hi, hlabel j hj, show cMap ⟨i, hi⟩ = cMap ⟨j, hj⟩ from heq]
    have hz : componentCount (S I ∩ S J) = 0 := by
      rw [he]
      exact (ENat.card_eq_zero_iff_empty _).mpr
        (ConnectedComponents.isEmpty_iff_isEmpty.mpr ⟨fun x => x.property⟩)
    simp only [actualPairComponents, dif_pos hi, dif_pos hj,
      show componentCount (figure (types.get ⟨i, hi⟩) (p ⟨i, hi⟩) ∩
        figure (types.get ⟨j, hj⟩) (p ⟨j, hj⟩)) = 0 from hz, ENat.toNat_zero]
  unfold EulerRegionBound at heuler
  change planeRegions D ≤
    ((1 + (componentCount D).toNat +
      ((List.range types.length).map (selfBudgetAt types)).sum +
      ((indexPairs types.length).map (actualPairComponents types p)).sum : ℕ) : ℕ∞) at heuler
  rw [hc, ENat.toNat_natCast] at heuler
  have hfinite : planeRegions D ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) heuler
  have hNat := ENat.toNat_le_toNat heuler (ENat.natCast_ne_top _)
  rw [ENat.toNat_natCast] at hNat
  have hb := predicted_regions_upper_from_euler types hn label c (planeRegions D).toNat
    hlabel_lt hlabel_surj (actualPairComponents types p) hbound hzero hNat
  change planeRegions D ≤ _
  rw [← ENat.natCast_toNat hfinite]
  exact_mod_cast hb


end StarRegions
