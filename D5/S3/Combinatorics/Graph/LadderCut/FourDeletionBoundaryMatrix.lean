/- GID: D5/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/LadderCut/FourDeletionBoundaryMatrix
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The integral boundary matrix in surviving triangle and four-face bases. -/

import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionEvenCokernel
import D5.S3.LinearAlgebra.IntegralSplit
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.LinearAlgebra.Isomorphisms

/-! The ordered boundary after quotienting out the triangle chains of a subcomplex. -/

set_option autoImplicit false

noncomputable section

open CategoryTheory Limits
open D5.S3.Geometry.FiniteSimplicialSingularHomology

namespace BipartiteLadder.FourDeletionCokernel

open private boundary_generator_enumerated linearMap_eq_of_faceGenerators from
  D5.S3.Combinatorics.Graph.LadderCut.FourDeletionOrderedCocycle

variable {V : Type} [LinearOrder V]
variable (K B : PreAbstractSimplicialComplex V)

/-- The triangle indices of the relative ordered chain group. -/
abbrev SurvivingTriangle :=
  {s : Finset V // s ∈ K ∧ s.card = 3 ∧ s ∉ B}

-- Use the inherited action in the quotient map and its coordinate equivalence.
instance (priority := high) : Module ℤ (orderedGroup K 2 ⧸ faceSpan K B 2) :=
  Submodule.Quotient.module (faceSpan K B 2)

private def SurvivingTriangle.face (t : SurvivingTriangle K B) : Face K 2 :=
  ⟨t.val, t.property.1, t.property.2.1⟩

/-- The ordered chain group is the free integer module on its increasing faces. -/
def orderedFaceCoordinates (p : ℕ) : orderedGroup K p ≃ₗ[ℤ] (Face K p →₀ ℤ) := by
  classical
  exact (ModuleCat.coprodIsoDirectSum (fun _ : Face K p => Z)).toLinearEquiv.trans
    (finsuppLEquivDirectSum ℤ ℤ (Face K p)).symm

private theorem orderedFaceCoordinates_generator {p : ℕ} (s : Face K p) :
    orderedFaceCoordinates K p (faceGenerator K s) = Finsupp.single s 1 := by
  classical
  have h := congrArg (fun f => f (1 : ℤ))
    (ModuleCat.ι_coprodIsoDirectSum_hom (fun _ : Face K p => Z) s)
  change (finsuppLEquivDirectSum ℤ ℤ (Face K p)).symm
    ((ModuleCat.coprodIsoDirectSum (fun _ : Face K p => Z)).hom (faceι K s 1)) = _
  rw [show (ModuleCat.coprodIsoDirectSum (fun _ : Face K p => Z)).hom (faceι K s 1) =
    DirectSum.lof ℤ (Face K p) (fun _ => ℤ) s 1 from h]
  exact finsuppLEquivDirectSum_symm_lof ℤ ℤ (Face K p) s 1

private def survivingProjection : orderedGroup K 2 →ₗ[ℤ] (SurvivingTriangle K B →₀ ℤ) :=
  (Finsupp.lcomapDomain (SurvivingTriangle.face K B)
    (fun _ _ h => Subtype.ext (congrArg (fun s : Face K 2 => s.val) h))).comp
      (orderedFaceCoordinates K 2).toLinearMap

private theorem survivingProjection_generator (s : Face K 2) (t : SurvivingTriangle K B) :
    survivingProjection K B (faceGenerator K s) t = if s.val = t.val then 1 else 0 := by
  classical
  change orderedFaceCoordinates K 2 (faceGenerator K s) (t.face K B) = _
  rw [orderedFaceCoordinates_generator, Finsupp.single_apply]
  have h : s = t.face K B ↔ s.val = t.val := Subtype.ext_iff
  rw [if_congr h rfl rfl]

/-- The quotient by the subcomplex's triangle span has one free generator per surviving
triangle. The forward map restricts ordered face coordinates. -/
def survivingTriangleCoordinates :
    (orderedGroup K 2 ⧸ faceSpan K B 2) ≃ₗ[ℤ] (SurvivingTriangle K B →₀ ℤ) := by
  classical
  let span := faceSpan K B 2
  let π := survivingProjection K B
  have hkill : span ≤ LinearMap.ker π := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, hs, rfl⟩
    apply LinearMap.mem_ker.mpr
    ext t
    change survivingProjection K B (faceGenerator K s) t = 0
    rw [survivingProjection_generator]
    have hne : s.val ≠ t.val := fun h => t.property.2.2 (h ▸ hs)
    simp [hne]
  let project := span.liftQ π hkill
  let lift := Finsupp.linearCombination ℤ
    (fun t : SurvivingTriangle K B => span.mkQ (faceGenerator K (t.face K B)))
  have hproject (s : Face K 2) : project (span.mkQ (faceGenerator K s)) =
      survivingProjection K B (faceGenerator K s) := rfl
  have hsingle (t : SurvivingTriangle K B) :
      survivingProjection K B (faceGenerator K (t.face K B)) = Finsupp.single t 1 := by
    ext u
    rw [survivingProjection_generator, Finsupp.single_apply]
    exact if_congr (show t.val = u.val ↔ t = u from Subtype.ext_iff.symm) rfl rfl
  have hlift (t : SurvivingTriangle K B) :
      lift (Finsupp.single t 1) = span.mkQ (faceGenerator K (t.face K B)) := by
    dsimp only [lift]
    rw [Finsupp.linearCombination_single]
    exact (int_smul_eq_zsmul (Submodule.Quotient.module span) 1 _).trans (one_zsmul _)
  refine LinearEquiv.ofLinearMap project lift ?_ ?_
  · apply Finsupp.basisSingleOne.ext
    intro t
    simp only [LinearMap.comp_apply, Finsupp.coe_basisSingleOne,
      hlift, hproject, hsingle, LinearMap.id_apply]
  · have heq : (lift.comp project).comp span.mkQ = span.mkQ := by
      apply linearMap_eq_of_faceGenerators
      intro s
      simp only [LinearMap.comp_apply, hproject]
      by_cases hs : s.val ∈ B
      · have hz : span.mkQ (faceGenerator K s) = 0 :=
          (Submodule.Quotient.mk_eq_zero span).mpr (Submodule.subset_span ⟨s, hs, rfl⟩)
        rw [← hproject, hz, map_zero, map_zero]
      · let t : SurvivingTriangle K B := ⟨s.val, s.property.1, s.property.2, hs⟩
        change lift (survivingProjection K B (faceGenerator K (t.face K B))) =
          span.mkQ (faceGenerator K (t.face K B))
        rw [hsingle, hlift]
    apply LinearMap.ext
    intro x
    obtain ⟨c, rfl⟩ := span.mkQ_surjective x
    exact LinearMap.congr_fun heq c

/-- The ordered four-faces label the chosen basis of three-chains. -/
def fourFaceBasis : Module.Basis (Face K 3) ℤ (orderedGroup K 3) :=
  Module.Basis.ofRepr (orderedFaceCoordinates K 3)

private theorem fourFaceBasis_generator (s : Face K 3) :
    fourFaceBasis K s = faceGenerator K s := by
  apply (orderedFaceCoordinates K 3).injective
  exact ((fourFaceBasis K).repr_self s).trans (orderedFaceCoordinates_generator K s).symm

/-- The surviving triangle basis of the relative two-chains. -/
def survivingTriangleBasis :
    Module.Basis (SurvivingTriangle K B) ℤ (orderedGroup K 2 ⧸ faceSpan K B 2) :=
  Module.Basis.ofRepr (survivingTriangleCoordinates K B)

/-- The ordered degree-three boundary followed by the quotient projection. -/
def projectedBoundary :
    orderedGroup K 3 →ₗ[ℤ] (orderedGroup K 2 ⧸ faceSpan K B 2) :=
  (faceSpan K B 2).mkQ.comp (d₃ K)

variable [Fintype V]

instance : Fintype (SurvivingTriangle K B) := by
  classical
  unfold SurvivingTriangle
  infer_instance

/-- The projected boundary in the original ordered face bases. -/
def projectedBoundaryMatrix : Matrix (SurvivingTriangle K B) (Face K 3) ℤ := by
  classical
  let _ : DecidableEq (Face K 3) := Classical.decEq _
  exact (projectedBoundary K B).toMatrix (fourFaceBasis K) (survivingTriangleBasis K B)

def deletedTriangle (s : Face K 3) (j : Fin 4) : Face K 2 :=
  eraseFace K s (s.val.orderIsoOfFin s.property.2 j)

omit [Fintype V] in
private theorem deletedTriangle_injective (s : Face K 3) :
    Function.Injective (fun j => (deletedTriangle K s j).val) := by
  intro i j h
  apply (s.val.orderIsoOfFin s.property.2).injective
  apply Subtype.ext
  exact (Finset.erase_inj s.val ((s.val.orderIsoOfFin s.property.2) i).property).mp h

/-- The terms of a column are the ordered deletions, with rows restricted to
triangles outside the subcomplex. -/
theorem projectedBoundaryMatrix_apply (t : SurvivingTriangle K B) (s : Face K 3) :
    projectedBoundaryMatrix K B t s =
      ∑ j : Fin 4, if (deletedTriangle K s j).val = t.val then (-1 : ℤ) ^ (j : ℕ) else 0 := by
  classical
  let _ : DecidableEq (Face K 3) := Classical.decEq _
  rw [projectedBoundaryMatrix, LinearMap.toMatrix_apply, fourFaceBasis_generator]
  change (survivingProjection K B (d₃ K (faceGenerator K s))) t = _
  rw [boundary_generator_enumerated]
  simp only [map_sum, map_zsmul, Finsupp.finsetSum_apply, Finsupp.smul_apply,
    survivingProjection_generator, zsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  change (-1 : ℤ) ^ (j : ℕ) * (if (deletedTriangle K s j).val = t.val then 1 else 0) = _
  by_cases h : (deletedTriangle K s j).val = t.val <;> simp [h]

/-- A surviving triangle obtained by deleting vertex number `j` has entry
`(-1)^j`, with the first vertex numbered zero. -/
theorem projectedBoundaryMatrix_deleted (s : Face K 3) (j : Fin 4)
    (t : SurvivingTriangle K B) (ht : (deletedTriangle K s j).val = t.val) :
    projectedBoundaryMatrix K B t s = (-1 : ℤ) ^ (j : ℕ) := by
  classical
  rw [projectedBoundaryMatrix_apply, Finset.sum_eq_single j]
  · simp [ht]
  · intro i _ hij
    have hne : (deletedTriangle K s i).val ≠ t.val :=
      fun h => hij (deletedTriangle_injective K s (h.trans ht.symm))
    simp [hne]
  · simp

/-- The cokernel of the projected boundary, in the relative chain group. -/
abbrev ProjectedCokernel :=
  (orderedGroup K 2 ⧸ faceSpan K B 2) ⧸ LinearMap.range (projectedBoundary K B)

instance (priority := high) : Module ℤ (ProjectedCokernel K B) :=
  Submodule.Quotient.module (LinearMap.range (projectedBoundary K B))

/-- Quotienting by the projected boundary gives the original presentation by
the tree-triangle span and the full boundary range. -/
def projectedCokernelEquiv :
    ProjectedCokernel K B ≃ₗ[ℤ] Cokernel K (faceSpan K B 2) :=
  (Submodule.quotEquivOfEq _ _ (LinearMap.range_comp (d₃ K) (faceSpan K B 2).mkQ)).trans
    (Submodule.quotientQuotientEquivQuotientSup (faceSpan K B 2) (LinearMap.range (d₃ K)))

/-- An integral change of basis to an identity block, with `c` remaining rows. -/
def ProjectedBoundaryHasBlockForm (c : ℕ) : Prop := by
  classical
  let _ : DecidableEq (SurvivingTriangle K B) := Classical.decEq _
  let _ : DecidableEq (Face K 3) := Classical.decEq _
  let f := projectedBoundary K B
  let r := @Module.finrank ℤ _ _ _ (LinearMap.range f).module
  let k := @Module.finrank ℤ _ _ _ (LinearMap.ker f).module
  exact ∃ (L : Matrix (Fin r ⊕ Fin c) (SurvivingTriangle K B) ℤ)
    (L' : Matrix (SurvivingTriangle K B) (Fin r ⊕ Fin c) ℤ)
    (S : Matrix (Face K 3) (Fin r ⊕ Fin k) ℤ)
    (S' : Matrix (Fin r ⊕ Fin k) (Face K 3) ℤ),
    L * L' = 1 ∧ L' * L = 1 ∧ S * S' = 1 ∧ S' * S = 1 ∧
      L * projectedBoundaryMatrix K B * S = Matrix.fromBlocks 1 0 0 0

variable {n : ℕ} [NeZero n] [LinearOrder (Vertex n)] {twisted : Bool} {hn : 5 ≤ n}

private theorem fourDeletionProjectedCokernel_free_finrank
    (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (hsub : T ≤ fourDeletionAuxGraph twisted hn) :
    let K := fourDeletionCutComplex twisted hn
    let B := fourDeletionTreeTriangleComplex T
    Module.Free ℤ (ProjectedCokernel K B) ∧
      Module.finrank ℤ (ProjectedCokernel K B) = (by
        classical
        exact if Allowed n twisted then 1 else 0) := by
  classical
  let K := fourDeletionCutComplex twisted hn
  let B := fourDeletionTreeTriangleComplex T
  change Module.Free ℤ (ProjectedCokernel K B) ∧
    Module.finrank ℤ (ProjectedCokernel K B) = (if Allowed n twisted then 1 else 0)
  by_cases h : Allowed n twisted
  · let e := (projectedCokernelEquiv K B).trans (fourDeletionCokernelEquivInt h T hT hsub)
    exact ⟨Module.Free.of_equiv e.symm, by simpa [h] using e.finrank_eq⟩
  · let e : ProjectedCokernel K B ≃ₗ[ℤ] (PUnit : Type) :=
      (projectedCokernelEquiv K B).trans (fourDeletionCokernelEquivZero h T hT hsub)
    exact ⟨Module.Free.of_equiv e.symm,
      e.finrank_eq.trans (by simp [h, Module.finrank_eq_zero_of_subsingleton])⟩

/-- The matrix on four-faces and surviving triangles admits an integral change
of basis to an identity block. The zero-row block has one row on the even seam
and zero rows on the odd seam. -/
theorem fourDeletionProjectedNormalForm (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (hsub : T ≤ fourDeletionAuxGraph twisted hn) :
    ProjectedBoundaryHasBlockForm (fourDeletionCutComplex twisted hn)
      (fourDeletionTreeTriangleComplex T) (by
        classical
        exact if Allowed n twisted then 1 else 0) := by
  classical
  let K := fourDeletionCutComplex twisted hn
  let B := fourDeletionTreeTriangleComplex T
  have hcoker := fourDeletionProjectedCokernel_free_finrank T hT hsub
  have hfree : Module.Free ℤ (ProjectedCokernel K B) := hcoker.1
  have hc : @Module.finrank ℤ (ProjectedCokernel K B) _ _
      (Submodule.Quotient.module (LinearMap.range (projectedBoundary K B))) =
        (if Allowed n twisted then 1 else 0) := hcoker.2
  rw [← hc]
  let _ : DecidableEq (SurvivingTriangle K B) := Classical.decEq _
  let _ : DecidableEq (Face K 3) := Classical.decEq _
  exact D5.S3.LinearAlgebra.IntegralSplit.exists_block_matrix
    (projectedBoundary K B) (fourFaceBasis K) (survivingTriangleBasis K B)

section PaperCounts

variable {W : Type} [DecidableEq W]

/-- The graph induced on a vertex set. -/
private abbrev inducedOn (G : SimpleGraph W) (s : Finset W) :=
  G.induce (s : Set W)

/-- The paper's 2-connected vertex sets have at least three vertices and
remain connected when any one vertex is removed. -/
private def twoConnectedSet (G : SimpleGraph W) (s : Finset W) : Prop :=
  3 ≤ s.card ∧ (inducedOn G s).Connected ∧
    ∀ x ∈ s, (inducedOn G (s.erase x)).Connected

/-- The count `c_k(G)` in equation (1.1) of Agarwal, Basak, Dubey and Ghosh. -/
def connectedVertexSetCount [Finite W] (G : SimpleGraph W) (k : ℕ) : ℕ :=
  Nat.card {s : Finset W // s.card = k ∧ (inducedOn G s).Connected}

/-- The count `b_j(G)` in equation (1.1), where `j = k + 1`. -/
def twoConnectedVertexSetCount [Finite W] (G : SimpleGraph W) (j : ℕ) : ℕ :=
  Nat.card {s : Finset W // s.card = j ∧ twoConnectedSet G s}

/-- The signed expression in equation (1.1) of arXiv:2612.16996v1. -/
def paperBeta [Fintype W] (G : SimpleGraph W) (k : ℕ) : ℤ :=
  ((Fintype.card W - 1).choose (k - 1) : ℤ) -
    connectedVertexSetCount G k + twoConnectedVertexSetCount G (k + 1)

private theorem connected_inducedOn_of_erase (G : SimpleGraph W) (s : Finset W)
    (hs : 3 ≤ s.card) (h : ∀ x ∈ s, (inducedOn G (s.erase x)).Connected) :
    (inducedOn G s).Connected := by
  have hne : s.Nonempty := Finset.card_pos.mp (by omega)
  refine (SimpleGraph.connected_iff _).mpr ⟨?_, ⟨⟨hne.choose, hne.choose_spec⟩⟩⟩
  intro u v
  have hpair : ({u.val, v.val} : Finset W).card ≤ 2 := by
    exact (Finset.card_insert_le _ _).trans (by simp)
  obtain ⟨x, hx, huv⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({u.val, v.val} : Finset W).card < s.card by omega)
  have hu : u.val ∈ s.erase x := Finset.mem_erase.mpr
    ⟨fun he => huv (by simp [he]), u.property⟩
  have hv : v.val ∈ s.erase x := Finset.mem_erase.mpr
    ⟨fun he => huv (by simp [he]), v.property⟩
  let e := G.induceHomOfLE (show (↑(s.erase x) : Set W) ⊆ ↑s from Finset.erase_subset _ _)
  exact (h x hx).preconnected ⟨u.val, hu⟩ ⟨v.val, hv⟩ |>.map e.toHom

private theorem card_complement_partition [Fintype W] (a : ℕ)
    (ha : a ≤ Fintype.card W) (p q : Finset W → Prop)
    (h : ∀ s, s.card = a → (p s ↔ ¬ q sᶜ)) :
    Nat.card {s : Finset W // p s ∧ s.card = a} +
      Nat.card {s : Finset W // s.card = Fintype.card W - a ∧ q s} =
      (Fintype.card W).choose a := by
  classical
  let A := {d : Finset W // d.card = a}
  let P (d : A) := p d.val
  let left : {s : Finset W // p s ∧ s.card = a} ≃ {d : A // P d} :=
    { toFun := fun s => ⟨⟨s.val, s.property.2⟩, s.property.1⟩
      invFun := fun d => ⟨d.val.val, d.property, d.val.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let right : {s : Finset W // s.card = Fintype.card W - a ∧ q s} ≃ {d : A // ¬ P d} :=
    { toFun := fun s => by
        have hc : s.valᶜ.card = a := by
          rw [Finset.card_compl, s.property.1]
          omega
        exact ⟨⟨s.valᶜ, hc⟩, fun hp => (h _ hc).mp hp (by simpa using s.property.2)⟩
      invFun := fun d => ⟨d.val.valᶜ, by rw [Finset.card_compl, d.val.property],
        Classical.not_not.mp (fun hq => d.property ((h _ d.val.property).mpr hq))⟩
      left_inv := fun s => Subtype.ext (compl_compl s.val)
      right_inv := fun d => Subtype.ext (Subtype.ext (compl_compl d.val.val)) }
  rw [Nat.card_congr left, Nat.card_congr right, ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl P)]
  let e : A ≃ ↥((Finset.univ : Finset W).powersetCard a) :=
    Equiv.subtypeEquivRight (fun s => by simp [Finset.mem_powersetCard])
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe, Finset.card_powersetCard,
    Finset.card_univ]

end PaperCounts

omit [NeZero n] [LinearOrder (Vertex n)] in
private theorem vertex_card : Fintype.card (Vertex n) = 2 * n := by
  simp [Vertex, Nat.mul_comm]

omit [LinearOrder (Vertex n)] in
private theorem survivor_connected_compl (d : Finset (Vertex n)) :
    (rowSurvivorGraph twisted (by omega : 2 ≤ n) d).Connected ↔
      (inducedOn (rowGraph n twisted (by omega : 2 ≤ n)) dᶜ).Connected := by
  let e : rowSurvivorGraph twisted (by omega : 2 ≤ n) d ≃g
      inducedOn (rowGraph n twisted (by omega : 2 ≤ n)) dᶜ :=
    { toEquiv := Equiv.subtypeEquivRight (fun _ => Finset.mem_compl.symm)
      map_rel_iff' := Iff.rfl }
  exact e.connected_iff

omit [LinearOrder (Vertex n)] in
private theorem four_face_iff_disconnected (d : Finset (Vertex n)) (hd : d.card = 4) :
    d ∈ fourDeletionCutComplex twisted hn ↔
      ¬ (rowSurvivorGraph twisted (by omega : 2 ≤ n) d).Connected := by
  constructor
  · rintro ⟨_, s, hs, hc, hds⟩
    rwa [Finset.eq_of_subset_of_card_le hds (hd.trans hs.symm).ge]
  · exact fun h => ⟨Finset.card_pos.mp (by omega), d, hd, h, Finset.Subset.rfl⟩

omit [LinearOrder (Vertex n)] in
private theorem triangle_face_iff_not_twoConnected (s : Finset (Vertex n)) (hs : s.card = 3) :
    s ∈ fourDeletionCutComplex twisted hn ↔
      ¬ twoConnectedSet (rowGraph n twisted (by omega : 2 ≤ n)) sᶜ := by
  classical
  let G := rowGraph n twisted (by omega : 2 ≤ n)
  have hc : 3 ≤ sᶜ.card := by rw [Finset.card_compl, vertex_card, hs]; omega
  have herase (x : Vertex n) :
      (rowSurvivorGraph twisted (by omega : 2 ≤ n) (insert x s)).Connected ↔
        (inducedOn G (sᶜ.erase x)).Connected := by
    rw [survivor_connected_compl (hn := hn), Finset.compl_insert]
  constructor
  · rintro ⟨_, d, hd, hdis, hsd⟩ htwo
    obtain ⟨x, hxd, hxs⟩ :=
      Finset.exists_mem_notMem_of_card_lt_card (show s.card < d.card by omega)
    have he : insert x s = d := Finset.eq_of_subset_of_card_le
      (Finset.insert_subset_iff.mpr ⟨hxd, hsd⟩) (by
        rw [Finset.card_insert_of_notMem hxs, hs, hd])
    exact hdis (he ▸ (herase x).mpr (htwo.2.2 x (Finset.mem_compl.mpr hxs)))
  · intro h
    by_contra hface
    have hall : ∀ x ∈ sᶜ, (inducedOn G (sᶜ.erase x)).Connected := by
      intro x hx
      by_contra hd
      have hxs := Finset.mem_compl.mp hx
      exact hface ⟨Finset.card_pos.mp (by omega), insert x s,
        by rw [Finset.card_insert_of_notMem hxs, hs], fun hh => hd ((herase x).mp hh),
        Finset.subset_insert _ _⟩
    exact h ⟨hc, connected_inducedOn_of_erase G sᶜ hc hall, hall⟩

omit [LinearOrder (Vertex n)] in
private theorem fourFace_card_eq_facets :
    Fintype.card (Face (fourDeletionCutComplex twisted hn) 3) =
      Nat.card {d : Finset (Vertex n) // Maximal (· ∈ fourDeletionCutComplex twisted hn) d} := by
  rw [← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro d
  rw [fourDeletionCutComplex_facet_iff]
  change (d ∈ fourDeletionCutComplex twisted hn ∧ d.card = 4) ↔ _
  constructor
  · rintro ⟨hface, hcard⟩
    exact ⟨hcard, (row_not_connected_iff_fourDeletionPattern twisted hn hcard).mp
      ((four_face_iff_disconnected (hn := hn) d hcard).mp hface)⟩
  · rintro ⟨hcard, hpattern⟩
    exact ⟨(four_face_iff_disconnected (hn := hn) d hcard).mpr
      ((row_not_connected_iff_fourDeletionPattern twisted hn hcard).mpr hpattern), hcard⟩

omit [LinearOrder (Vertex n)] in
/-- Four-faces are exactly the facets. Their complements partition the
sets of size `2n - 4` with the connected sets counted by `c_{2n-4}`. -/
theorem fourDeletionFacetCount :
    Nat.card {d : Finset (Vertex n) // Maximal (· ∈ fourDeletionCutComplex twisted hn) d} +
      connectedVertexSetCount (rowGraph n twisted (by omega : 2 ≤ n)) (2 * n - 4) =
      (2 * n).choose 4 := by
  rw [← fourFace_card_eq_facets (twisted := twisted) (hn := hn)]
  have h := card_complement_partition 4 (show 4 ≤ Fintype.card (Vertex n) by
    rw [vertex_card]; omega)
    (· ∈ fourDeletionCutComplex twisted hn)
    (fun s => (inducedOn (rowGraph n twisted (by omega : 2 ≤ n)) s).Connected)
    (fun d hd => (four_face_iff_disconnected (hn := hn) d hd).trans
      (not_congr (survivor_connected_compl (hn := hn) d)))
  rw [vertex_card] at h
  simpa only [← Nat.card_eq_fintype_card, connectedVertexSetCount, vertex_card] using h

omit [LinearOrder (Vertex n)] in
private theorem fourDeletionTriangleCount :
    Fintype.card (Face (fourDeletionCutComplex twisted hn) 2) +
      twoConnectedVertexSetCount (rowGraph n twisted (by omega : 2 ≤ n)) (2 * n - 3) =
      (2 * n).choose 3 := by
  have h := card_complement_partition 3 (show 3 ≤ Fintype.card (Vertex n) by
    rw [vertex_card]; omega)
    (· ∈ fourDeletionCutComplex twisted hn)
    (twoConnectedSet (rowGraph n twisted (by omega : 2 ≤ n)))
    (triangle_face_iff_not_twoConnected (hn := hn))
  rw [vertex_card] at h
  simpa only [← Nat.card_eq_fintype_card, twoConnectedVertexSetCount, vertex_card] using h

/-- The surviving rows together with the paper's 2-connected sets use up
exactly `choose (2n - 1) 3` indices. -/
theorem fourDeletionSurvivingTriangleCount (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (hsub : T ≤ fourDeletionAuxGraph twisted hn) :
    Fintype.card (SurvivingTriangle (fourDeletionCutComplex twisted hn)
      (fourDeletionTreeTriangleComplex T)) +
      twoConnectedVertexSetCount (rowGraph n twisted (by omega : 2 ≤ n)) (2 * n - 3) =
      (2 * n - 1).choose 3 := by
  classical
  let K := fourDeletionCutComplex twisted hn
  let B := fourDeletionTreeTriangleComplex T
  have hle : B ≤ K := fourDeletionTreeTriangleComplex_le twisted hn T hsub
  let eLeft : Face B 2 ≃ {s : Face K 2 // s.val ∈ B} :=
    { toFun := fun s => ⟨⟨s.val, hle s.property.1, s.property.2⟩, s.property.1⟩
      invFun := fun s => ⟨s.val.val, s.property, s.val.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let eRight : SurvivingTriangle K B ≃ {s : Face K 2 // s.val ∉ B} :=
    { toFun := fun s => ⟨⟨s.val, s.property.1, s.property.2.1⟩, s.property.2.2⟩
      invFun := fun s => ⟨s.val.val, s.val.property.1, s.val.property.2, s.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hp := Fintype.card_congr
    ((Equiv.sumCongr eLeft eRight).trans (Equiv.sumCompl (fun s : Face K 2 => s.val ∈ B)))
  rw [Fintype.card_sum, fourDeletionTreeTriangle_card T hT] at hp
  have ht := fourDeletionTriangleCount (twisted := twisted) (hn := hn)
  have hPascal : (2 * n).choose 3 = (2 * n - 1).choose 2 + (2 * n - 1).choose 3 := by
    conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, Nat.choose_succ_succ']
  change _ = Fintype.card (Face K 2) at hp
  change Fintype.card (Face K 2) + _ = _ at ht
  change Fintype.card (SurvivingTriangle K B) + _ = _
  omega

/-- The signed column count minus the surviving-row count is the paper's
`β_{2n-4}` for either ladder. -/
theorem fourDeletionFacetSubSurvivingTriangle_eq_beta (T : SimpleGraph (Vertex n))
    (hT : T.IsTree) (hsub : T ≤ fourDeletionAuxGraph twisted hn) :
    (Nat.card {d : Finset (Vertex n) //
      Maximal (· ∈ fourDeletionCutComplex twisted hn) d} : ℤ) -
      Fintype.card (SurvivingTriangle (fourDeletionCutComplex twisted hn)
        (fourDeletionTreeTriangleComplex T)) =
      paperBeta (rowGraph n twisted (by omega : 2 ≤ n)) (2 * n - 4) := by
  have hf := fourDeletionFacetCount (twisted := twisted) (hn := hn)
  have ht := fourDeletionSurvivingTriangleCount T hT hsub
  have hPascal : (2 * n).choose 4 = (2 * n - 1).choose 3 + (2 * n - 1).choose 4 := by
    conv_lhs => rw [show 2 * n = (2 * n - 1) + 1 by omega, Nat.choose_succ_succ']
  have hs : (2 * n - 1).choose (2 * n - 4 - 1) = (2 * n - 1).choose 4 := by
    rw [show 2 * n - 4 - 1 = 2 * n - 1 - 4 by omega, Nat.choose_symm (by omega)]
  unfold paperBeta
  rw [vertex_card, hs, show 2 * n - 4 + 1 = 2 * n - 3 by omega]
  omega

/-- The normal form has one zero row on the bipartite seam and none on the
other seam. The zero columns number the paper's beta plus the zero rows. -/
theorem fourDeletionProjectedBlockCounts (T : SimpleGraph (Vertex n)) (hT : T.IsTree)
    (hsub : T ≤ fourDeletionAuxGraph twisted hn) :
    let K := fourDeletionCutComplex twisted hn
    let B := fourDeletionTreeTriangleComplex T
    let f := projectedBoundary K B
    let c : ℕ := by
      classical
      exact if Allowed n twisted then 1 else 0
    let r := @Module.finrank ℤ _ _ _ (LinearMap.range f).module
    let k := @Module.finrank ℤ _ _ _ (LinearMap.ker f).module
    Module.finrank ℤ (ProjectedCokernel K B) = c ∧
      r = Fintype.card (SurvivingTriangle K B) - c ∧
      (k : ℤ) =
        paperBeta (rowGraph n twisted (by omega : 2 ≤ n)) (2 * n - 4) + c := by
  classical
  let K := fourDeletionCutComplex twisted hn
  let B := fourDeletionTreeTriangleComplex T
  let f := projectedBoundary K B
  let c : ℕ := if Allowed n twisted then 1 else 0
  let r := @Module.finrank ℤ _ _ _ (LinearMap.range f).module
  let k := @Module.finrank ℤ _ _ _ (LinearMap.ker f).module
  have hc : Module.finrank ℤ (ProjectedCokernel K B) = c :=
    (fourDeletionProjectedCokernel_free_finrank T hT hsub).2
  let _ := Module.Finite.of_basis (fourFaceBasis K)
  let _ := Module.Finite.of_basis (survivingTriangleBasis K B)
  have hsource : Module.finrank ℤ (orderedGroup K 3) = Fintype.card (Face K 3) :=
    Module.finrank_eq_card_basis (fourFaceBasis K)
  have htarget : Module.finrank ℤ (orderedGroup K 2 ⧸ faceSpan K B 2) =
      Fintype.card (SurvivingTriangle K B) :=
    Module.finrank_eq_card_basis (survivingTriangleBasis K B)
  have hcols : r + k = Fintype.card (Face K 3) :=
    f.finrank_range_add_finrank_ker.trans hsource
  have hrows : c + r =
      Fintype.card (SurvivingTriangle K B) := by
    have h := (LinearMap.range f).finrank_quotient_add_finrank
    change Module.finrank ℤ (ProjectedCokernel K B) + _ = _ at h
    rwa [hc, htarget] at h
  have hβ : (Fintype.card (Face K 3) : ℤ) - Fintype.card (SurvivingTriangle K B) =
      paperBeta (rowGraph n twisted (by omega : 2 ≤ n)) (2 * n - 4) :=
    by
      rw [fourFace_card_eq_facets (twisted := twisted) (hn := hn)]
      exact fourDeletionFacetSubSurvivingTriangle_eq_beta T hT hsub
  change Module.finrank ℤ (ProjectedCokernel K B) = c ∧
    r = Fintype.card (SurvivingTriangle K B) - c ∧ (k : ℤ) = _ + c
  refine ⟨hc, ?_, ?_⟩ <;> omega

end BipartiteLadder.FourDeletionCokernel
