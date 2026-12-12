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
  have hcoker : Module.Free ℤ (ProjectedCokernel K B) ∧
      Module.finrank ℤ (ProjectedCokernel K B) = (if Allowed n twisted then 1 else 0) := by
    by_cases h : Allowed n twisted
    · let e := (projectedCokernelEquiv K B).trans (fourDeletionCokernelEquivInt h T hT hsub)
      exact ⟨Module.Free.of_equiv e.symm, by simpa [h] using e.finrank_eq⟩
    · let e : ProjectedCokernel K B ≃ₗ[ℤ] (PUnit : Type) :=
        (projectedCokernelEquiv K B).trans (fourDeletionCokernelEquivZero h T hT hsub)
      exact ⟨Module.Free.of_equiv e.symm,
        e.finrank_eq.trans (by simp [h, Module.finrank_eq_zero_of_subsingleton])⟩
  have hfree : Module.Free ℤ (ProjectedCokernel K B) := hcoker.1
  have hc : @Module.finrank ℤ (ProjectedCokernel K B) _ _
      (Submodule.Quotient.module (LinearMap.range (projectedBoundary K B))) =
        (if Allowed n twisted then 1 else 0) := hcoker.2
  rw [← hc]
  let _ : DecidableEq (SurvivingTriangle K B) := Classical.decEq _
  let _ : DecidableEq (Face K 3) := Classical.decEq _
  exact D5.S3.LinearAlgebra.IntegralSplit.exists_block_matrix
    (projectedBoundary K B) (fourFaceBasis K) (survivingTriangleBasis K B)

end BipartiteLadder.FourDeletionCokernel
