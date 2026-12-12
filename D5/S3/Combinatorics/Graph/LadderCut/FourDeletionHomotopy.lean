/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionHomotopy
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The physical ladder cut complex at cut size 2n minus 4 is a wedge of two- and three-spheres. -/

import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionBoundaryMatrix
import D5.S3.Geometry.Gluing.DiagonalReducedMappingCone
import D5.S3.Geometry.Gluing.OrientedTetrahedronBoundary
import D5.S3.Geometry.Gluing.ReducedMappingCone

/-! # The homotopy type of the four-deletion ladder complex

The geometric attachment class is compared with the signed projected boundary before
the two integral changes of basis are applied to the reduced cone.
-/

set_option autoImplicit false

open Set
open scoped BigOperators ContinuousMap

namespace BipartiteLadder.FourDeletionCokernel

open D5.S3.Geometry
open Gluing.ReducedMappingCone
open CubeSphereWedge
open CompactWedgeFiniteFactor (base)
open SingletonRetractionBasedInverse (BasedEquivalence)

noncomputable section

private abbrev wedgeBase (J : Type) : SphereWedge J :=
  base (fun _ : J => CubeSphereWedge.sphereBase)

private def matrixConeNormalForm {J I R K C : Type}
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] [Fintype K] [DecidableEq K]
    [Fintype C] [DecidableEq C]
    (A : Matrix J I ℤ)
    (L : Matrix (R ⊕ C) J ℤ) (L' : Matrix J (R ⊕ C) ℤ)
    (S : Matrix I (R ⊕ K) ℤ) (S' : Matrix (R ⊕ K) I ℤ)
    (hLL' : L * L' = 1) (hL'L : L' * L = 1)
    (hSS' : S * S' = 1) (hS'S : S' * S = 1)
    (h : L * A * S = blockMatrix R K C) :
    BasedEquivalence (target (wedgeBase I) (matrixMap A) (wedgeBase J))
      (mixedSphereWedgeBase K C) := by
  let E := matrixBasedEquivalence L L' hL'L hLL'
  let F := matrixBasedEquivalence S' S hSS' hS'S
  let B := blockMatrix R K C
  have hm : B * S' = L * A := by
    change blockMatrix R K C * S' = L * A
    rw [← h, Matrix.mul_assoc, hSS', Matrix.mul_one]
  let H := wedgeHomotopyOfClasses (matrixMap_comp_base L A) (matrixMap_comp_base B S')
    (fun i => by rw [matrixMap_comp_class, matrixMap_comp_class, hm])
  exact chain (targetHomotopyEquivalence (wedgeBase I) (matrixMap A) (wedgeBase _) E).val
    (chain (sourceHomotopyEquivalence (wedgeBase I) (wedgeBase _) _ (matrixMap B) F H)
      (blockMatrixConeEquivalence R K C))

section Radial

open FiniteConeCollapse (realization_mem_iff)
open FiniteSubcomplexCylinder (Space Subspace)
open FiniteThreeSkeletonQuotient (Tetrahedron cell boundary mem_boundary)
open Gluing.FiniteAttachmentHomotopy (radialCell radialBoundary)

variable {V : Type} [Fintype V] [DecidableEq V] {P : PreAbstractSimplicialComplex V}

private theorem cell_coordinates (i : Tetrahedron P) (x : Space (cell i)) :
    x.val ∈ FiniteConeCollapse.faceSimplex i.val := by
  obtain ⟨s, hs, hx⟩ := (realization_mem_iff _ _).mp x.property
  exact ⟨hx.1, hx.2.1, fun v hv => hx.2.2 v (fun h => hv (hs.1 h))⟩

private theorem radial_coordinates (i : Tetrahedron P) (x : Space (radialCell (boundary i))) :
    (∀ w, 0 ≤ x.val w) ∧ (∑ w, x.val w) = 1 ∧
      (∀ v ∉ i.val, x.val (Sum.inr v) = 0) ∧
      ∃ v ∈ i.val, x.val (Sum.inr v) = 0 := by
  obtain ⟨s, hs, hx⟩ := (realization_mem_iff _ _).mp x.property
  refine ⟨hx.1, hx.2.1, ?_⟩
  have hne : i.val.Nonempty := Finset.card_pos.mp (by rw [i.property.2]; decide)
  rcases hs.2.2 with he | hb
  · have hz (v : V) : x.val (Sum.inr v) = 0 := hx.2.2 _ (by simp [← Finset.mem_toRight, he])
    exact ⟨fun v _ => hz v, by obtain ⟨v, hv⟩ := hne; exact ⟨v, hv, hz v⟩⟩
  · have hp := ((mem_boundary i _).mp hb).1
    refine ⟨fun v hv => hx.2.2 _ (fun h => hv (hp.subset (Finset.mem_toRight.mpr h))), ?_⟩
    obtain ⟨v, hv, hvs⟩ := Finset.exists_of_ssubset hp
    exact ⟨v, hv, hx.2.2 _ (fun h => hvs (Finset.mem_toRight.mpr h))⟩

private def radialCoordinateMap (i : Tetrahedron P) :
    C(Space (radialCell (boundary i)), Space (cell i)) := by
  let q (x : Space (radialCell (boundary i))) (v : V) :=
    if v ∈ i.val then x.val (Sum.inr v) + x.val (Sum.inl ()) / 4 else 0
  have hq (x) : q x ∈ FiniteConeCollapse.realization (cell i) := by
    obtain ⟨hn, hs, hz, _⟩ := radial_coordinates i x
    refine (realization_mem_iff _ _).mpr ⟨i.val,
      ⟨le_rfl, Finset.card_pos.mp (by rw [i.property.2]; decide)⟩, ?_, ?_, ?_⟩
    · intro v
      dsimp only [q]
      split
      · exact add_nonneg (hn _) (div_nonneg (hn _) (by norm_num))
      · exact le_rfl
    · rw [Fintype.sum_sum_type, Fintype.sum_unique] at hs
      have hsum : (∑ v ∈ i.val, x.val (Sum.inr v)) = ∑ v, x.val (Sum.inr v) :=
        Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hz v hv)
      simp only [q, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_add_distrib,
        Finset.sum_const, i.property.2, nsmul_eq_mul]
      rw [hsum]
      linarith
    · intro v hv
      simp [q, hv]
  refine ⟨fun x => ⟨q x, hq x⟩, (continuous_pi fun v => ?_).subtype_mk _⟩
  by_cases hv : v ∈ i.val
  · have h₁ : Continuous (fun x : Space (radialCell (boundary i)) => x.val (Sum.inr v)) :=
      (continuous_apply _).comp continuous_subtype_val
    have h₂ : Continuous (fun x : Space (radialCell (boundary i)) => x.val (Sum.inl ())) :=
      (continuous_apply _).comp continuous_subtype_val
    simp only [q, ite_eq_left hv]
    exact h₁.add (h₂.div_const (4 : ℝ))
  · simpa only [q, ite_eq_right hv] using (continuous_const : Continuous (fun _ : Space _ => (0 : ℝ)))

/-- The radial apex goes to the barycenter and the base keeps its ambient coordinates. -/
private def radialCellChart (i : Tetrahedron P) :
    Space (radialCell (boundary i)) ≃ₜ Space (cell i) := by
  classical
  let F := radialCoordinateMap i
  have hf : Function.Bijective F := by
    constructor
    · intro x y h
      obtain ⟨hxn, _, hxz, u, hu, hxu⟩ := radial_coordinates i x
      obtain ⟨hyn, _, hyz, v, hv, hyv⟩ := radial_coordinates i y
      have e (w) (hw : w ∈ i.val) :
          x.val (Sum.inr w) + x.val (Sum.inl ()) / 4 =
          y.val (Sum.inr w) + y.val (Sum.inl ()) / 4 := by
        have hw' := congrArg (fun z : Space (cell i) => z.val w) h
        simpa [F, radialCoordinateMap, hw] using hw'
      have ea : x.val (Sum.inl ()) = y.val (Sum.inl ()) := by
        have eu := e u hu
        have ev := e v hv
        linarith [hyn (Sum.inr u), hxn (Sum.inr v)]
      apply Subtype.ext
      funext w
      rcases w with (_ | w)
      · exact ea
      · by_cases hw : w ∈ i.val
        · linarith [e w hw]
        · rw [hxz _ hw, hyz _ hw]
    · intro x
      obtain ⟨hn, hs, hz⟩ := cell_coordinates i x
      have hne : i.val.Nonempty := Finset.card_pos.mp (by rw [i.property.2]; decide)
      let m := i.val.inf' hne x.val
      have hm (v : V) (hv : v ∈ i.val) : m ≤ x.val v := Finset.inf'_le _ hv
      obtain ⟨u, hu, hmu⟩ := Finset.exists_mem_eq_inf' hne x.val
      have hm0 : 0 ≤ m := by rw [show m = x.val u from hmu]; exact hn u
      let s := i.val.erase u
      have hsB : s ∈ boundary i := (mem_boundary i s).mpr
        ⟨Finset.erase_ssubset hu, Finset.card_pos.mp (by
          rw [Finset.card_erase_of_mem hu, i.property.2]; decide)⟩
      let y : Unit ⊕ V → ℝ := Sum.elim (fun _ => 4 * m)
        (fun v => if v ∈ i.val then x.val v - m else 0)
      have hsum : (∑ v ∈ i.val, x.val v) = 1 :=
        (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => hz v hv)).trans hs
      have hy : y ∈ FiniteConeCollapse.realization (radialCell (boundary i)) := by
        refine (realization_mem_iff _ _).mpr ⟨({()} : Finset Unit).disjSum s, ?_, ?_, ?_, ?_⟩
        · refine ⟨⟨Sum.inl (), by simp⟩, Or.inr ?_, Or.inr ?_⟩
          · rw [Finset.toLeft_disjSum]
            rfl
          · simpa using hsB
        · rintro (_ | v)
          · exact mul_nonneg (by norm_num) hm0
          · by_cases hv : v ∈ i.val
            · simpa [y, hv] using sub_nonneg.mpr (hm v hv)
            · simp [y, hv]
        · simp only [y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
            Finset.sum_const, Finset.card_univ, Fintype.card_unit,
            ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_sub_distrib,
            hsum, Finset.sum_const, i.property.2, nsmul_eq_mul]
          ring
        · rintro (_ | v) hv
          · simp at hv
          · by_cases hvi : v ∈ i.val
            · have he : v = u := by simpa [s, hvi] using hv
              subst v
              simp [y, hu, show x.val u = m from hmu.symm]
            · simp [y, hvi]
      refine ⟨⟨y, hy⟩, Subtype.ext (funext fun v => ?_)⟩
      change (if v ∈ i.val then y (Sum.inr v) + y (Sum.inl ()) / 4 else 0) = x.val v
      by_cases hv : v ∈ i.val
      · simp [y, hv]
      · simp [hv, hz v hv]
  letI := FiniteSimplicialJoin.realizationCompactSpace (radialCell (boundary i))
  exact (show Continuous (Equiv.ofBijective F hf) from F.continuous).homeoOfEquivCompactToT2

open CategoryTheory Limits
open Gluing.FiniteAttachmentHomotopy (Attachment simplicialInclusion radialAttaching
  radialBoundaryInclusion radialBoundaryProjection vertexAt)
open CompactWedgeFiniteFactor (FamilyWedge point point_base)
open FiniteConeUnionWedge (Collapse collapseMap)
open FiniteTwoSkeletonQuotient (core twoSkeleton Triangle EvaluatesOnCharts)
open FiniteThreeSkeletonQuotient (attaching boundaryChart Pushout)

private def radialBaseChart (i : Tetrahedron P) :
    Subspace (radialCell (boundary i)) (radialBoundary (boundary i)) ≃ₜ
      Subspace (cell i) (boundary i) := by
  let f := radialBoundaryProjection (boundary i)
  let g := radialBoundaryInclusion (boundary i)
  have fzero (x : Subspace (radialCell (boundary i)) (radialBoundary (boundary i))) :
      x.val.val (Sum.inl ()) = 0 := by
    obtain ⟨s, hs, h⟩ := (realization_mem_iff _ _).mp x.property
    have he : s.toLeft = ∅ := hs.2.1.resolve_right (fun h => h)
    exact h.2.2 _ (by simp [← Finset.mem_toLeft, he])
  let e : Space (boundary i) ≃ₜ Subspace (cell i) (boundary i) :=
    ⟨⟨fun x => ⟨⟨x.val, (FiniteConeUnionWedge.realizationInclusion inf_le_left x).property⟩,
        x.property⟩, fun x => ⟨x.val.val, x.property⟩, fun _ => rfl, fun _ => rfl⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  refine (show _ ≃ₜ Space (boundary i) from
    ⟨⟨f, g, ?_, fun _ => rfl⟩, f.continuous, g.continuous⟩).trans e
  intro x
  apply Subtype.ext
  apply Subtype.ext
  funext w
  rcases w with (_ | v)
  · exact (fzero x).symm
  · rfl

private theorem radialCellChart_boundary (i : Tetrahedron P)
    (x : Subspace (radialCell (boundary i)) (radialBoundary (boundary i))) :
    radialCellChart i x.val = (radialBaseChart i x).val := by
  obtain ⟨s, hs, h⟩ := (realization_mem_iff _ _).mp x.property
  have hl : s.toLeft = ∅ := hs.2.1.resolve_right (fun h => h)
  have hz : x.val.val (Sum.inl ()) = 0 := h.2.2 _ (by simp [← Finset.mem_toLeft, hl])
  apply Subtype.ext
  funext v
  change (if v ∈ i.val then x.val.val (Sum.inr v) + x.val.val (Sum.inl ()) / 4 else 0) =
    x.val.val (Sum.inr v)
  by_cases hv : v ∈ i.val
  · simp [hv, hz]
  · simp [hv, (radial_coordinates i x.val).2.2.1 v hv]

private def sigmaCharts {J : Type} {X Y : J → Type}
    [∀ j, TopologicalSpace (X j)] [∀ j, TopologicalSpace (Y j)]
    (e : ∀ j, X j ≃ₜ Y j) : (Σ j, X j) ≃ₜ Σ j, Y j where
  toFun x := ⟨x.1, e x.1 x.2⟩
  invFun y := ⟨y.1, (e y.1).symm y.2⟩
  left_inv := by rintro ⟨i, x⟩; simp
  right_inv := by rintro ⟨i, x⟩; simp
  continuous_toFun := continuous_sigma fun j => continuous_sigmaMk.comp (e j).continuous
  continuous_invFun := continuous_sigma fun j => continuous_sigmaMk.comp (e j).symm.continuous

variable {Q : PreAbstractSimplicialComplex V}
variable (v : Tetrahedron P → V) (hv : ∀ i, ({v i} : Finset V) ∈ boundary i)

private def physicalAttachment (a : core P Q)
    (hQ : ∀ i, ({v i} : Finset V) ∈ Q) :
    C(FamilyWedge (fun i => vertexAt (boundary i) (v i) (hv i)), Collapse (core P Q)) :=
  descendWedge _ (fun i => (attaching P Q).comp ((ContinuousMap.sigmaMk i).comp
    ⟨fun x => ⟨FiniteConeUnionWedge.realizationInclusion inf_le_left x, x.property⟩,
      (continuous_subtype_val.subtype_mk _).subtype_mk _⟩))
    (fun i => by
      apply Quotient.sound
      right
      exact ⟨(FiniteVertexCylinder.vertexPoint Q (v i) (hQ i)).property, a.property⟩)

private def actualRadialIso (a : core P Q) (hQ : ∀ i, ({v i} : Finset V) ∈ Q) :
    Attachment (simplicialInclusion (fun i => radialCell (boundary i))
      (fun i => radialBoundary (boundary i)))
      (radialAttaching boundary v hv (physicalAttachment v hv a hQ)) ≅ Pushout P Q := by
  let eb := sigmaCharts (fun i : Tetrahedron P => radialBaseChart i)
  let e := TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) eb
  let ed := sigmaCharts (fun i : Tetrahedron P => radialCellChart i)
  let d := TopCat.isoOfHomeo (X := TopCat.of _) (Y := TopCat.of _) ed
  let f := TopCat.ofHom (radialAttaching boundary v hv (physicalAttachment v hv a hQ))
  let g := TopCat.ofHom (simplicialInclusion (fun i : Tetrahedron P => radialCell (boundary i))
    (fun i => radialBoundary (boundary i)))
  let f' := TopCat.ofHom (attaching P Q)
  let g' := TopCat.ofHom (simplicialInclusion (cell (K := P)) boundary)
  have hf : f ≫ 𝟙 _ = e.hom ≫ f' := by
    ext x
    rcases x with ⟨i, x⟩
    change physicalAttachment v hv a hQ
      (point _ i (radialBoundaryProjection (boundary i) x)) =
        attaching P Q ⟨i, radialBaseChart i x⟩
    rfl
  have hg : g ≫ d.hom = e.hom ≫ g' := by
    apply TopCat.ext
    intro x
    rcases x with ⟨i, x⟩
    change (⟨i, radialCellChart i x.val⟩ : Σ j : Tetrahedron P, Space (cell j)) =
      ⟨i, (radialBaseChart i x).val⟩
    exact congrArg (Sigma.mk i) (radialCellChart_boundary i x)
  haveI : IsIso e.hom := e.isIso_hom
  haveI : IsIso d.hom := d.isIso_hom
  letI := @pushout.map_isIso _ _ _ _ _ _ _ _ f g _ f' g' _ (𝟙 _) d.hom e.hom hf hg
    inferInstance d.isIso_hom e.isIso_hom
  exact asIso (pushout.map f g f' g' (𝟙 _) d.hom e.hom hf hg)

end Radial

section Tree

open FiniteConeCollapse (faceSimplex realization_mem_iff)
open FiniteSubcomplexCylinder (Space Subspace)
open FiniteElementaryCollapse (CollapsePair)

variable {V : Type} [Fintype V] [DecidableEq V]

private def treeComplexOn (G : SimpleGraph V) (S : Finset V) :
    PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ s.card ≤ 2 ∧
    (∀ u ∈ s, ∀ v ∈ s, u ≠ v → G.Adj u v) ∧ s ⊆ S}
  isRelLowerSet_faces := fun {_} h => ⟨h.1, fun _ hst hn =>
    ⟨hn, (Finset.card_le_card hst).trans h.2.1,
      fun u hu v hv huv => h.2.2.1 u (hst hu) v (hst hv) huv, hst.trans h.2.2.2⟩⟩

private theorem treeComplexOn_contractible (G : SimpleGraph V) (S : Finset V)
    (hG : (G.induce (S : Set V)).IsTree) : ContractibleSpace (Space (treeComplexOn G S)) := by
  classical
  refine Finset.strongInductionOn (p := fun S => (G.induce (S : Set V)).IsTree →
    ContractibleSpace (Space (treeComplexOn G S))) S ?_ hG
  intro S ih hG
  let H := G.induce (S : Set V)
  let _ : Nonempty ↥(S : Set V) := hG.connected.nonempty
  by_cases hn : Nontrivial ↥(S : Set V)
  · letI := hn
    obtain ⟨a, ha⟩ := hG.exists_vert_degree_one_of_nontrivial
    obtain ⟨b, hab, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp ha
    have hab' : G.Adj a.val b.val := hab
    let P : CollapsePair V :=
      { ambient := treeComplexOn G S
        lower := {a.val}
        apex := b.val
        lower_nonempty := by simp
        apex_notMem := by simpa using hab'.ne.symm
        upper_mem := ⟨Finset.insert_nonempty _ _,
        (Finset.card_insert_le _ _).trans (by simp), by
          intro u hu v hv huv
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact (huv rfl).elim
          · exact hab'.symm
          · exact hab'
          · exact (huv rfl).elim,
          by simp [Finset.insert_subset_iff]⟩
        free := by
          intro s hs hsub
          have hsa : a.val ∈ s := hsub.subset (Finset.mem_singleton_self _)
          have hc := Finset.card_lt_card hsub
          obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp (show s.card = 2 by
            have hs₂ := hs.2.1
            simp at hc
            omega)
          rcases (show a.val = u ∨ a.val = v by simpa using hsa) with h | h
          · have hvS := hs.2.2.2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
            have he : H.Adj a ⟨v, hvS⟩ :=
              hs.2.2.1 _ hsa _ (by simp) (by simpa [h] using huv)
            have hvb : v = b.val := congrArg Subtype.val (huniq _ he)
            simp [h, hvb, Finset.pair_comm]
          · have huS := hs.2.2.2 (Finset.mem_insert_self u _)
            have he : H.Adj a ⟨u, huS⟩ :=
              hs.2.2.1 _ hsa _ (by simp) (by simpa [h] using huv.symm)
            have hub : u = b.val := congrArg Subtype.val (huniq _ he)
            simp [h, hub] }
    have hret : P.retained = treeComplexOn G (S.erase a.val) := by
      ext s
      change (s.Nonempty ∧ s.card ≤ 2 ∧ _ ∧ s ⊆ S) ∧ ¬ ({a.val} : Finset V) ⊆ s ↔ _
      change _ ↔ s.Nonempty ∧ s.card ≤ 2 ∧ _ ∧ s ⊆ S.erase a.val
      simp only [Finset.singleton_subset_iff, Finset.subset_erase]
      tauto
    let e : (H.induce ({a} : Set ↥(S : Set V))ᶜ) ≃g G.induce ↑(S.erase a.val) :=
      { toEquiv :=
          { toFun := fun x => ⟨x.val.val, Finset.mem_erase.mpr
              ⟨fun he => x.property (Subtype.ext he), x.val.property⟩⟩
            invFun := fun x => ⟨⟨x.val, (Finset.mem_erase.mp x.property).2⟩,
              fun he => (Finset.mem_erase.mp x.property).1 (congrArg Subtype.val he)⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
        map_rel_iff' := Iff.rfl }
    have htree : (G.induce ↑(S.erase a.val)).IsTree :=
      e.isTree_iff.mp ⟨hG.connected.induce_compl_singleton_of_degree_eq_one ha,
        hG.isAcyclic.of_comap (Function.Embedding.subtype _)⟩
    have hc := ih _ (Finset.erase_ssubset a.property) htree
    let _ : ContractibleSpace (Space P.retained) := hret ▸ hc
    exact P.collapseEquiv.contractibleSpace
  · letI : Subsingleton ↥(S : Set V) := not_nontrivial_iff_subsingleton.mp hn
    let a : ↥(S : Set V) := Classical.choice inferInstance
    have ha : ({a.val} : Finset V) ∈ treeComplexOn G S := ⟨by simp, by simp,
      by simp, by simp⟩
    let x₀ := FiniteVertexCylinder.vertexPoint _ a.val ha
    let _ : Nonempty (Space (treeComplexOn G S)) := ⟨x₀⟩
    let _ : Subsingleton (Space (treeComplexOn G S)) := ⟨fun x y => by
      have coords (z : Space (treeComplexOn G S)) : z.val = Pi.single a.val (1 : ℝ) := by
        obtain ⟨s, hs, hz⟩ := (realization_mem_iff _ _).mp z.property
        have hlo : s ⊆ {a.val} := by
          intro v hv
          exact Finset.mem_singleton.mpr
            (congrArg Subtype.val (Subsingleton.elim ⟨v, hs.2.2.2 hv⟩ a))
        have hzero v (hv : v ≠ a.val) : z.val v = 0 :=
          hz.2.2 v (fun h => hv (Finset.mem_singleton.mp (hlo h)))
        have hsum : (∑ v ∈ ({a.val} : Finset V), z.val v) = 1 :=
          (Finset.sum_subset (Finset.subset_univ _) (by simpa using hzero)).trans hz.2.1
        funext v
        by_cases hv : v = a.val
        · subst v
          simpa using hsum
        · simp [Pi.single_eq_of_ne hv, hzero v hv]
      exact Subtype.ext ((coords x).trans (coords y).symm)⟩
    infer_instance

private theorem treeTriangle_contractible {n : ℕ} [NeZero n]
    (T : SimpleGraph (Vertex n)) (hT : T.IsTree) :
    ContractibleSpace (Space (fourDeletionTreeTriangleComplex T)) := by
  classical
  let e : (T.induce (↑(Finset.univ : Finset (Vertex n)) : Set (Vertex n))) ≃g T :=
    { toEquiv := ⟨Subtype.val, fun v => ⟨v, by simp⟩, fun _ => rfl, fun _ => rfl⟩
      map_rel_iff' := Iff.rfl }
  have hc := treeComplexOn_contractible T Finset.univ (e.isTree_iff.mpr hT)
  have h : treeComplexOn T Finset.univ = fourDeletionSpanningTreeComplex T := by
    ext s
    change (_ ∧ _ ∧ _ ∧ s ⊆ Finset.univ) ↔ _
    simp [fourDeletionSpanningTreeComplex]
  let _ : ContractibleSpace (Space (fourDeletionSpanningTreeComplex T)) := h ▸ hc
  exact (fourDeletionTreeTriangleCollapse T hT).val.collapseEquiv.contractibleSpace

end Tree

section Charts

open CompactWedgeFiniteFactor (FamilyWedge point point_base)
open FiniteSubcomplexCylinder (Space Subspace)
open FiniteConeUnionWedge (Collapse collapseMap)
open FiniteTwoSkeletonQuotient (core twoSkeleton Triangle EvaluatesOnCharts)
open FiniteThreeSkeletonQuotient (Tetrahedron cell boundary attaching boundaryChart)
open Gluing.FiniteAttachmentHomotopy (vertexAt)
open OrientedTetrahedronBoundary (chart chart_base)

private theorem wedge_ext {J : Type} {X : J → Type} [∀ j, TopologicalSpace (X j)]
    (b : ∀ j, X j) {Y : Type} [TopologicalSpace Y] {f g : C(FamilyWedge b, Y)}
    (hb : f (base b) = g (base b)) (h : ∀ j z, f (point b j z) = g (point b j z)) :
    f = g := by
  ext x
  induction x using Quotient.inductionOn with
  | h x =>
    rcases x with (_ | ⟨j, z⟩)
    · exact hb
    · exact h j z

private def wedgeChart {J : Type} {X Y : J → Type}
    [∀ j, TopologicalSpace (X j)] [∀ j, TopologicalSpace (Y j)]
    (a : ∀ j, X j) (b : ∀ j, Y j) (e : ∀ j, X j ≃ₜ Y j)
    (he : ∀ j, e j (a j) = b j) : BasedEquivalence (base a) (base b) := by
  let f := descendWedge a
    (fun j => (point b j).comp ⟨e j, (e j).continuous⟩)
    (fun j => by change point b j (e j (a j)) = _; rw [he, point_base])
  let g := descendWedge b
    (fun j => (point a j).comp ⟨(e j).symm, (e j).symm.continuous⟩)
    (fun j => by change point a j ((e j).symm (b j)) = _; rw [← he, Homeomorph.symm_apply_apply, point_base])
  have hf : f (base a) = base b := rfl
  have hg : g (base b) = base a := rfl
  refine ⟨f, g, hf, hg, ?_, ?_⟩
  · refine (ContinuousMap.HomotopyRel.refl _ _).cast ?_ rfl
    symm
    apply wedge_ext a (by simp [hf, hg])
    intro j z
    change g (f (point a j z)) = _
    simp [f, g]
  · refine (ContinuousMap.HomotopyRel.refl _ _).cast ?_ rfl
    symm
    apply wedge_ext b (by simp [hf, hg])
    intro j z
    change f (g (point b j z)) = _
    simp [f, g]

private def basedHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {x : X} {y : Y} (h : e x = y) : BasedEquivalence x y := by
  refine ⟨⟨e, e.continuous⟩, ⟨e.symm, e.symm.continuous⟩, h,
    by change e.symm y = x; rw [← h, Homeomorph.symm_apply_apply], ?_, ?_⟩
  · exact (ContinuousMap.HomotopyRel.refl _ _).cast (by ext z; exact (e.symm_apply_apply z).symm) rfl
  · exact (ContinuousMap.HomotopyRel.refl _ _).cast (by ext z; exact (e.apply_symm_apply z).symm) rfl

variable {V : Type} [Fintype V] [LinearOrder V] [DecidableEq V]
  {P Q : PreAbstractSimplicialComplex V}

private abbrev tetraOrder (i : Tetrahedron P) := (i.val.orderIsoOfFin i.property.2).toEquiv

private abbrev tetraMark (i : Tetrahedron P) : V := (tetraOrder i 0).val

omit [Fintype V] [DecidableEq V] in
private theorem tetraMark_boundary (i : Tetrahedron P) :
    ({tetraMark i} : Finset V) ∈ boundary i :=
  (FiniteThreeSkeletonQuotient.mem_boundary i _).mpr
    ⟨Finset.ssubset_iff_subset_ne.mpr ⟨by simp [tetraMark],
      fun h => by have hh := congrArg Finset.card h; simp [i.property.2] at hh⟩, by simp⟩

private def boundarySphere (i : Tetrahedron P) : Sphere ≃ₜ Space (boundary i) :=
  (chart i (tetraOrder i)).trans
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨FiniteConeUnionWedge.realizationInclusion inf_le_left x, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }

private theorem boundarySphere_base (i : Tetrahedron P) :
    boundarySphere i sphereBase = vertexAt (boundary i) (tetraMark i) (tetraMark_boundary i) :=
  Subtype.ext (chart_base i (tetraOrder i))

private def triangleSquare (t : Triangle P Q) :=
  OrientedTriangleChart.squareSphere t (t.val.orderIsoOfFin t.property.2.1).toEquiv

private def squareTarget (P Q : PreAbstractSimplicialComplex V) :=
  wedgeChart (FiniteTwoSkeletonQuotient.sphereBase (K := P) (B := Q))
    (fun _ : Triangle P Q => sphereBase) (fun t => (triangleSquare t).symm)
    (fun t => (triangleSquare t).symm_apply_eq.mpr
      (OrientedTriangleChart.squareSphere_base t _).symm)

end Charts

section Composition

open CategoryTheory Limits
open scoped unitInterval
open FiniteSubcomplexCylinder (Space Subspace)
open FiniteConeUnionWedge (Collapse collapseMap realizationInclusion)
open CompactWedgeFiniteFactor (base point)
open FiniteTwoSkeletonQuotient (core twoSkeleton Triangle EvaluatesOnCharts)
open FiniteThreeSkeletonQuotient (Tetrahedron boundary attaching)
open FiniteSimplicialSingularHomology (Face)
open TetrahedronFacePinch (faceLoop faceLoop_apply facet facetChart facetOrder orderedFaces)
open FiniteThreeSkeletonQuotient (faceChart wedge_attaching_triangle wedge_attaching_collapsed)

private def forgetBase {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x : X} {y : Y}
    (E : BasedEquivalence x y) : X ≃ₕ Y :=
  ⟨E.forward, E.backward, ⟨E.left.toHomotopy⟩, ⟨E.right.toHomotopy⟩⟩

variable {V : Type} [Fintype V] [LinearOrder V] [DecidableEq V]
  {P Q : PreAbstractSimplicialComplex V}

private def collapseCore (hQP : Q ≤ P) (v : V) (hv : ({v} : Finset V) ∈ Q)
    [ContractibleSpace (Space Q)] :
    Space P ≃ₕ FiniteThreeSkeletonQuotient.TotalQuotient P Q := by
  let A := Subspace P Q
  let e : Space Q ≃ₜ A :=
    ⟨⟨fun x => ⟨realizationInclusion hQP x, x.property⟩, fun x => ⟨x.val.val, x.property⟩,
      fun _ => rfl, fun _ => rfl⟩, (continuous_subtype_val.subtype_mk _).subtype_mk _,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let a := e (FiniteVertexCylinder.vertexPoint Q v hv)
  letI : ContractibleSpace A := e.symm.contractibleSpace
  let R := FiniteSubcomplexCylinder.retraction P Q hQP
  let p := e.prodCongr (Homeomorph.refl I)
  let VQ := FiniteVertexCylinder.retraction Q v hv
  have hp (z : A × I) : (p (VQ (p.symm z)).val).2 = 0 ∨
      (p (VQ (p.symm z)).val).1 = a := by
    rcases (VQ (p.symm z)).property with hb | hx
    · exact Or.inl hb
    · exact Or.inr (congrArg e hx)
  let Ra : SingletonRetractionBasedInverse.CylinderRetraction a :=
    ⟨⟨fun z => ⟨p (VQ (p.symm z)).val, hp z⟩, (p.continuous.comp
      (continuous_subtype_val.comp (VQ.continuous.comp p.symm.continuous))).subtype_mk _⟩,
      fun z hz => by
        have hz' : (p.symm z).2 = 0 ∨
            (p.symm z).1 = FiniteVertexCylinder.vertexPoint Q v hv := hz.imp id
          (fun h => by change e.symm z.1 = _; rw [h]; exact e.symm_apply_apply _)
        change p (VQ (p.symm z)).val = z
        rw [FiniteVertexCylinder.retraction_fixed Q v hv ⟨p.symm z, hz'⟩]
        exact p.apply_symm_apply z⟩
  exact forgetBase (FiniteConeUnionWedge.contractibleCollapse A
    ((FiniteConeUnionWedge.realization_closed Q).preimage continuous_subtype_val) a R
    (FiniteSubcomplexCylinder.retraction_fixed P Q hQP) Ra).val

private abbrev physicalMarks (P : PreAbstractSimplicialComplex V) :=
  fun i : Tetrahedron P => Gluing.FiniteAttachmentHomotopy.vertexAt
    (boundary i) (tetraMark i) (tetraMark_boundary i)

private def cubeSource (P : PreAbstractSimplicialComplex V) :=
  wedgeChart (physicalMarks P) (fun _ => sphereBase) (fun i => (boundarySphere i).symm)
    (fun i => (boundarySphere i).symm_apply_eq.mpr (boundarySphere_base i).symm)

private def chartedAttachment (a : core P Q)
    (hQ : ∀ i : Tetrahedron P, ({tetraMark i} : Finset V) ∈ Q)
    (e : Collapse (core P Q) ≃ₜ CompactWedgeFiniteFactor.FamilyWedge
      (FiniteTwoSkeletonQuotient.sphereBase (K := P) (B := Q))) :
    C(SphereWedge (Tetrahedron P), SphereWedge (Triangle P Q)) :=
  (squareTarget P Q).forward.comp
    ((⟨e, e.continuous⟩ : C(_, _)).comp
      ((physicalAttachment tetraMark tetraMark_boundary a hQ).comp (cubeSource P).backward))

private theorem chartedAttachment_base (a : core P Q)
    (hQ : ∀ i : Tetrahedron P, ({tetraMark i} : Finset V) ∈ Q)
    {e : Collapse (core P Q) ≃ₜ _} (he : EvaluatesOnCharts e) :
    chartedAttachment a hQ e (wedgeBase (Tetrahedron P)) = wedgeBase (Triangle P Q) :=
  (congrArg (squareTarget P Q).forward (he.apply_core a a.property)).trans
    (squareTarget P Q).forward_point

private theorem faceOrder_eq (i : Tetrahedron P) (j : Fin 4)
    (hc : (facet i (tetraOrder i j)).card = 3) :
    orderedFaces i (tetraOrder i) (tetraOrder i j) =
      ((facet i (tetraOrder i j)).orderIsoOfFin hc).toEquiv := by
  apply Equiv.ext
  intro l
  apply Subtype.ext
  have hcoe {v w : FiniteSimplexBoundarySphere.FaceIndex V i.val} (h : v = w)
      (e : Fin 3 ≃ FiniteSimplexBoundarySphere.FaceIndex V (facet i v)) :
      ((h ▸ e : Fin 3 ≃ FiniteSimplexBoundarySphere.FaceIndex V (facet i w)) l).val =
        (e l).val := by
    subst w
    rfl
  simp only [orderedFaces, hcoe]
  change (tetraOrder i (((tetraOrder i).symm (tetraOrder i j)).succAbove l)).val = _
  rw [(tetraOrder i).symm_apply_apply]
  have hmono : StrictMono (fun l : Fin 3 => (tetraOrder i (j.succAbove l)).val) :=
    (i.val.orderEmbOfFin i.property.2).strictMono.comp (Fin.strictMono_succAbove j)
  exact congrFun (Finset.orderEmbOfFin_unique hc
    (fun l => (facetOrder i (tetraOrder i) j l).property) hmono) l

private theorem attachmentFaceClass
    {e : Collapse (core P Q) ≃ₜ _} (he : EvaluatesOnCharts e)
    (i : Tetrahedron P) (j : Fin 4) (m : ℤ) :
    postcompose (squareTarget P Q).forward (squareTarget P Q).forward_point
        (loopClass (faceLoop (B := Q) i (orderedFaces i (tetraOrder i)) (tetraOrder i j))) ^ m =
      ∏ t : Triangle P Q, summandClass t ^
        (if (deletedTriangle P i j).val = t.val then m else 0) := by
  classical
  let d := deletedTriangle P i j
  let order := orderedFaces i (tetraOrder i) (tetraOrder i j)
  let p := (squareTarget P Q).forward
  let hp := (squareTarget P Q).forward_point
  let s := facet i (tetraOrder i j)
  have hd : d.val = s := by
    ext x
    simp [d, s, deletedTriangle, FiniteSimplicialSingularHomology.eraseFace, facet, tetraOrder]
  have hc : s.card = 3 := hd ▸ d.property.2
  have hmem : s ∈ P := hd ▸ d.property.1
  have hsub : s ⊆ i.val := Finset.erase_subset _ _
  change _ = ∏ t : Triangle P Q, summandClass t ^ (if d.val = t.val then m else 0)
  rw [hd, postcompose_loopClass]
  by_cases h : s ∈ Q
  · have hconst :
        postcomposeLoop p hp (faceLoop (B := Q) i (orderedFaces i (tetraOrder i)) (tetraOrder i j)) =
          GenLoop.const := by
      apply GenLoop.ext
      intro z
      change p (faceLoop (B := Q) i (orderedFaces i (tetraOrder i)) (tetraOrder i j) z) = _
      rw [faceLoop_apply he]
      exact (congrArg p (wedge_attaching_collapsed he i hsub hc h
        (OrientedTriangleChart.squareFace order z))).trans hp
    have hne (t : Triangle P Q) : s ≠ t.val := fun ht => t.property.2.2 (ht ▸ h)
    change loopClass (postcomposeLoop p hp _) ^ m = _
    rw [hconst]
    change (1 : HomotopyGroup.Pi 2 _ (wedgeBase (Triangle P Q))) ^ m = _
    simp [hne]
  · let t : Triangle P Q := ⟨s, hmem, hc, h⟩
    have horder : order = (t.val.orderIsoOfFin t.property.2.1).toEquiv :=
      faceOrder_eq i j hc
    have hloop :
        postcomposeLoop p hp (faceLoop (B := Q) i (orderedFaces i (tetraOrder i)) (tetraOrder i j)) =
          summandLoop t := by
      apply GenLoop.ext
      intro z
      change p (faceLoop (B := Q) i (orderedFaces i (tetraOrder i)) (tetraOrder i j) z) = _
      rw [faceLoop_apply he]
      change p (e (attaching P Q ⟨i, faceChart i hsub t.property.2.1
        (OrientedTriangleChart.squareFace order z)⟩)) = _
      rw [wedge_attaching_triangle he i t hsub, horder,
        ← OrientedTriangleChart.squareSphere_apply]
      change point (fun _ : Triangle P Q => sphereBase) t
        ((triangleSquare t).symm (triangleSquare t (sphereQuotient z))) =
          point (fun _ : Triangle P Q => sphereBase) t (sphereQuotient z)
      rw [Homeomorph.symm_apply_apply]
    change loopClass (postcomposeLoop p hp _) ^ m = _
    rw [hloop, Finset.prod_eq_single t]
    · simp [t, summandClass]
    · intro u _ hu
      have hne : s ≠ u.val := fun huv => hu (Subtype.ext huv.symm)
      simp [hne]
    · simp

private def attachmentClassHomotopy (a : core P Q)
    (hQ : ∀ i : Tetrahedron P, ({tetraMark i} : Finset V) ∈ Q)
    {e : Collapse (core P Q) ≃ₜ _} (he : EvaluatesOnCharts e) :
    (chartedAttachment a hQ e).HomotopyRel (matrixMap (projectedBoundaryMatrix P Q))
      {wedgeBase (Tetrahedron P)} := by
  classical
  apply wedgeHomotopyOfClasses (chartedAttachment_base a hQ he) (matrixMap_base _)
  intro i
  let p := (squareTarget P Q).forward
  let hp := (squareTarget P Q).forward_point
  let f := (⟨e, e.continuous⟩ : C(_, _)).comp
    ((physicalAttachment tetraMark tetraMark_boundary a hQ).comp (cubeSource P).backward)
  have hf : f (wedgeBase (Tetrahedron P)) = base FiniteTwoSkeletonQuotient.sphereBase :=
    he.apply_core a a.property
  let q := postcomposeLoop f hf (summandLoop i)
  have hq (z : Fin 2 → I) : q z =
      e (attaching P Q
        ⟨i, OrientedTetrahedronBoundary.chart i (tetraOrder i) (sphereQuotient z)⟩) :=
    rfl
  have hclass := OrientedTetrahedronBoundary.attachment_class he i (tetraOrder i) q hq
  change postcompose p hp (loopClass q) = _
  rw [hclass, matrixMap_class]
  simp only [map_mul, map_inv]
  let faceClass (j : Fin 4) :=
    postcompose p hp (loopClass (faceLoop (B := Q) i (orderedFaces i (tetraOrder i))
      (tetraOrder i j)))
  change faceClass 0 * (faceClass 1)⁻¹ * faceClass 2 * (faceClass 3)⁻¹ = _
  calc
    _ = faceClass 0 ^ (1 : ℤ) * faceClass 1 ^ (-1 : ℤ) *
        faceClass 2 ^ (1 : ℤ) * faceClass 3 ^ (-1 : ℤ) := by simp
    _ = _ := by
      dsimp only [faceClass, p, hp]
      rw [attachmentFaceClass he i 0, attachmentFaceClass he i 1,
        attachmentFaceClass he i 2, attachmentFaceClass he i 3]
      simp only [← Finset.prod_mul_distrib, ← zpow_add]
      apply Finset.prod_congr rfl
      intro t _
      rw [projectedBoundaryMatrix_apply, Fin.sum_univ_four]
      apply congrArg (fun z : ℤ => summandClass t ^ z)
      norm_num [Fin.val_zero, Fin.val_one, Fin.val_two]

set_option maxHeartbeats 600000 in
private def cutComplexToMatrixCone [ContractibleSpace (Space Q)]
    (hQP : Q ≤ P) (hQ₂ : Q ≤ twoSkeleton P) (hDim : ∀ s ∈ P, s.card ≤ 4)
    (v₀ : V) (hv₀ : ({v₀} : Finset V) ∈ Q) (a : core P Q)
    (hQ : ∀ i : Tetrahedron P, ({tetraMark i} : Finset V) ∈ Q)
    {e : Collapse (core P Q) ≃ₜ _} (he : EvaluatesOnCharts e) :
    Space P ≃ₕ ReducedCylinder (wedgeBase (Tetrahedron P))
      (matrixMap (projectedBoundaryMatrix P Q)) := by
  let raw := physicalAttachment tetraMark tetraMark_boundary a hQ
  let rbase := base (physicalMarks P)
  let D := basedHomeomorph e (he.apply_core a a.property)
  let E := chain D (squareTarget P Q)
  let F := cubeSource P
  let f := chartedAttachment a hQ e
  let g := E.forward.comp raw
  have hg : g.HomotopyRel (f.comp F.forward) {rbase} :=
    (F.left.symm.compContinuousMap g).cast (by ext z; rfl) (by ext z; rfl)
  let G := sourceHomotopyEquivalence rbase (wedgeBase (Tetrahedron P)) g f F hg
  let H := attachmentClassHomotopy a hQ he
  let A := projectedBoundaryMatrix P Q
  let p := (collapseCore hQP v₀ hv₀).trans
    (FiniteThreeSkeletonQuotient.homeomorph hDim hQ₂).toHomotopyEquiv
  let q := (TopCat.homeoOfIso (actualRadialIso tetraMark tetraMark_boundary a hQ)).symm
  let q := q.toHomotopyEquiv
  let r := forgetBase (radialAttachmentEquivalence boundary tetraMark tetraMark_boundary raw).val
  let s := forgetBase (targetHomotopyEquivalence rbase raw (wedgeBase (Triangle P Q)) E).val
  let t := forgetBase G
  let u := forgetBase (attachingHomotopyEquivalence (wedgeBase _) f (matrixMap A) H)
  exact (((((p.trans q).trans r).trans s).trans t).trans u)

private abbrev kernelRank (P Q : PreAbstractSimplicialComplex V) :=
  @Module.finrank ℤ _ _ _ (LinearMap.ker (projectedBoundary P Q)).module

omit [DecidableEq V] in
private theorem projectedNormalFormCone (c : ℕ)
    (h : ProjectedBoundaryHasBlockForm P Q c) :
    Nonempty (ReducedCylinder (wedgeBase (Tetrahedron P)) (matrixMap (projectedBoundaryMatrix P Q))
      ≃ₕ MixedSphereWedge (Fin (kernelRank P Q)) (Fin c)) := by
  classical
  obtain ⟨L, L', S, S', hLL', hL'L, hSS', hS'S, hblock⟩ := h
  let r := @Module.finrank ℤ _ _ _ (LinearMap.range (projectedBoundary P Q)).module
  have block_eq : Matrix.fromBlocks (1 : Matrix (Fin r) (Fin r) ℤ) 0 0 0 =
      blockMatrix (Fin r) (Fin (kernelRank P Q)) (Fin c) := by
    ext (j | j) (i | i) <;> simp [blockMatrix, Matrix.one_apply]
  let _ : DecidableEq (SurvivingTriangle P Q) := Classical.decEq _
  let _ : DecidableEq (Face P 3) := Classical.decEq _
  exact ⟨forgetBase (matrixConeNormalForm (projectedBoundaryMatrix P Q) L L' S S'
    hLL' hL'L hSS' hS'S (hblock.trans block_eq))⟩

private theorem matrixConeOfComplex [ContractibleSpace (Space Q)]
    (hQP : Q ≤ P) (hQ₂ : Q ≤ twoSkeleton P) (hDim : ∀ s ∈ P, s.card ≤ 4)
    (hLow : ∀ s ∈ P, s.card ≤ 2 → s ∈ Q)
    (v₀ : V) (hv₀ : ({v₀} : Finset V) ∈ Q) :
    Nonempty (Space P ≃ₕ
      ReducedCylinder (wedgeBase (Tetrahedron P)) (matrixMap (projectedBoundaryMatrix P Q))) := by
  let a : core P Q := ⟨FiniteVertexCylinder.vertexPoint (twoSkeleton P) v₀ (hQ₂ hv₀),
    (FiniteVertexCylinder.vertexPoint Q v₀ hv₀).property⟩
  have hQ (i : Tetrahedron P) : ({tetraMark i} : Finset V) ∈ Q := by
    have hi : ({tetraMark i} : Finset V) ∈ boundary i := tetraMark_boundary i
    exact hLow _ hi.2.1 (by simp)
  obtain ⟨e, he⟩ := FiniteTwoSkeletonQuotient.exists_homeomorph hLow ⟨v₀, hQP hv₀⟩
  exact ⟨cutComplexToMatrixCone hQP hQ₂ hDim v₀ hv₀ a hQ he⟩

private theorem cutComplex_dimension {n : ℕ} [NeZero n] {twisted : Bool} {hn : 5 ≤ n}
    (s : Finset (Vertex n)) (hs : s ∈ fourDeletionCutComplex twisted hn) : s.card ≤ 4 := by
  obtain ⟨_, _, hc, _, h⟩ := hs
  exact (Finset.card_le_card h).trans_eq hc

private theorem treeTriangle_inSkeleton {n : ℕ} [NeZero n] {twisted : Bool} {hn : 5 ≤ n}
    (T : SimpleGraph (Vertex n)) (hsub : T ≤ fourDeletionAuxGraph twisted hn) :
    fourDeletionTreeTriangleComplex T ≤ twoSkeleton (fourDeletionCutComplex twisted hn) := by
  intro s hs
  refine ⟨fourDeletionTreeTriangleComplex_le twisted hn T hsub hs, ?_⟩
  rcases hs.2 with hc | ⟨u, v, w, _, _, _, rfl⟩
  · exact hc.trans (by decide)
  · calc
      _ ≤ ({v, w} : Finset (Vertex n)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 3 := Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp))

private theorem treeTriangle_containsLow {n : ℕ} [NeZero n] {twisted : Bool} {hn : 5 ≤ n}
    (T : SimpleGraph (Vertex n)) (s : Finset (Vertex n))
    (hs : s ∈ fourDeletionCutComplex twisted hn) (hc : s.card ≤ 2) :
    s ∈ fourDeletionTreeTriangleComplex T :=
  ⟨(fourDeletionCutComplex twisted hn |>.isRelLowerSet_faces hs).1, Or.inl hc⟩

private theorem fourDeletionMatrixCone {n : ℕ} [NeZero n] [LinearOrder (Vertex n)]
    {twisted : Bool} {hn : 5 ≤ n} (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (hsub : T ≤ fourDeletionAuxGraph twisted hn) :
    let P := fourDeletionCutComplex twisted hn
    let Q := fourDeletionTreeTriangleComplex T
    Nonempty (Space P ≃ₕ
      ReducedCylinder (wedgeBase (Tetrahedron P)) (matrixMap (projectedBoundaryMatrix P Q))) := by
  let P := fourDeletionCutComplex twisted hn
  let Q := fourDeletionTreeTriangleComplex T
  let v₀ : Vertex n := (⟨0, (by decide : 0 < 5).trans_le hn⟩, false)
  have hv₀ : ({v₀} : Finset (Vertex n)) ∈ Q := ⟨by simp, Or.inl (by simp)⟩
  have hContractible : ContractibleSpace (Space Q) := treeTriangle_contractible T hT
  exact @matrixConeOfComplex (Vertex n) _ _ instDecidableEqProd P Q hContractible
    (fourDeletionTreeTriangleComplex_le twisted hn T hsub)
    (treeTriangle_inSkeleton T hsub) (cutComplex_dimension (twisted := twisted) (hn := hn))
    (treeTriangle_containsLow (twisted := twisted) (hn := hn) T) v₀ hv₀

private theorem transNonempty {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] (e : Nonempty (X ≃ₕ Y)) (f : Nonempty (Y ≃ₕ Z)) :
    Nonempty (X ≃ₕ Z) :=
  Nonempty.map2 ContinuousMap.HomotopyEquiv.trans e f

/-- The physical ladder's `2n - 4` cut complex is a wedge of `c` two-spheres
and `β + c` three-spheres, where `c` is one exactly on the bipartite seam. -/
theorem fourDeletionHomotopy {n : ℕ} (twisted : Bool) (hn : 5 ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    ∃ k c : ℕ, (k : ℤ) = paperBeta (rowGraph n twisted (by omega : 2 ≤ n)) (2 * n - 4) + c ∧
      c = (by classical exact if Allowed n twisted then 1 else 0) ∧
      Nonempty (Space (fourDeletionCutComplex twisted hn) ≃ₕ MixedSphereWedge (Fin k) (Fin c)) := by
  let : NeZero n := ⟨by omega⟩
  let : LinearOrder (Vertex n) := inferInstanceAs (LinearOrder (Fin n ×ₗ Bool))
  classical
  obtain ⟨T, hsub, hT⟩ := (fourDeletionAuxGraph_connected twisted hn).exists_isTree_le
  let P := fourDeletionCutComplex twisted hn
  let Q := fourDeletionTreeTriangleComplex T
  let c : ℕ := if Allowed n twisted then 1 else 0
  have hnormal : ProjectedBoundaryHasBlockForm P Q c :=
    fourDeletionProjectedNormalForm (twisted := twisted) (hn := hn) T hT hsub
  have hCone := fourDeletionMatrixCone T hT hsub
  have hBlock := projectedNormalFormCone c hnormal
  exact ⟨kernelRank P Q, c, (fourDeletionProjectedBlockCounts T hT hsub).2.2, rfl,
    transNonempty hCone hBlock⟩

#print axioms fourDeletionHomotopy

end Composition

end

end BipartiteLadder.FourDeletionCokernel
