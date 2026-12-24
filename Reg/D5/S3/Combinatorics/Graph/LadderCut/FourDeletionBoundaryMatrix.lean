import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.LadderCut.FourDeletionBoundaryMatrix
import Reg.Support.UniverseSingleReadout

/-! The boundary coefficient varies with the surviving triangle. For a surviving
deletion its sign varies with the deleted vertex index.

The component projection theorem `rowComponentEquivColumn_mk` has been removed
from the four-deletion audit targets. Issue #43629 tracks the pending bindings
for the public helpers:

* `FourDeletionTreeTriangles`: `boundary_generator`.
* `FourDeletionOrderedCocycle`: `orderSign_flip`, `orderedTriangleEval_of_lt`,
  `orderedTriangleEval_swap`, `orderedTriangleEval_cycle`,
  `boundary_generator_enumerated`, `eraseFace_orderEmb`, `face_eq_quadruple`,
  and `linearMap_eq_of_faceGenerators`.
* `FourDeletionCocyclePrism`: `normalizingEdge_diag` and `normalizingEdge_anti`.

These helpers need source selections and full-law evidence in their respective
Reg mirrors. The registrations below concern the two matrix-entry theorems. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.LadderCut.FourDeletionBoundaryMatrix

open LeanInformationAudit
open _root_.BipartiteLadder.FourDeletionCokernel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.FiniteSimplicialSingularHomology (Face)
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)

private abbrev SignSignature := signature Unit (fun _ => Fin 4) (fun _ => ℤ)

private def signs : Realization SignSignature :=
  realize SignSignature (fun _ _ j => (-1 : ℤ) ^ (j : ℕ)) (fun e => nomatch e)

private def erasedSigns : Realization SignSignature :=
  realize SignSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev signArena : Arena where
  signature := SignSignature
  Law R := ∀ {V : Type} [LinearOrder V] (K B : PreAbstractSimplicialComplex V)
    [Fintype V] (s : Face K 3) (j : Fin 4) (t : SurvivingTriangle K B),
    (deletedTriangle K s j).val = t.val →
    projectedBoundaryMatrix K B t s = R.readout () () j

private abbrev full : PreAbstractSimplicialComplex (Fin 4) := ⊤

private def tetrahedron : Face full 3 :=
  ⟨Finset.univ, ⟨0, Finset.mem_univ _⟩, by simp⟩

private def row (j : Fin 4) : SurvivingTriangle full ⊥ :=
  ⟨(deletedTriangle full tetrahedron j).val,
    (deletedTriangle full tetrahedron j).property.1,
    (deletedTriangle full tetrahedron j).property.2, id⟩

private theorem erasedSigns_rejected : ¬ signArena.Law erasedSigns := by
  intro h
  have hz := h full ⊥ tetrahedron 0 (row 0) rfl
  have hs := projectedBoundaryMatrix_deleted full ⊥ tetrahedron 0 (row 0) rfl
  exact Int.one_ne_zero (by simpa [erasedSigns, realize] using hs.symm.trans hz)

private theorem signs_vary : ObservationalDependence SignSignature signs := by
  rintro ⟨⟩
  refine ⟨(), 0, 1, ?_⟩
  decide

def signEvidence : Registration signArena (type_of% @projectedBoundaryMatrix_deleted) where
  actual := signs
  bridge := Iff.rfl
  variation := ⟨@projectedBoundaryMatrix_deleted, erasedSigns, erasedSigns_rejected⟩
  sensitivity := sensitivity signArena.Law signs erasedSigns erasedSigns_rejected
  dependence := signs_vary

def signRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projectedBoundaryMatrix_deleted) (Realization SignSignature) Unit Unit where
  unitName := `BipartiteLadder.FourDeletionCokernel.projectedBoundaryMatrix_deleted.audit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.LadderCut.FourDeletionBoundaryMatrix.signEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨signArena⟩
  objectArena := .source ⟨signArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source signArena ⟨signEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize SignSignature
    (fun _ _ j => (-1 : ℤ) ^ (j : ℕ)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.FourDeletionBoundaryMatrix
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev MatrixParameters :=
  Σ V : Type, Σ _ : LinearOrder V, Σ K : PreAbstractSimplicialComplex V,
    Σ _ : PreAbstractSimplicialComplex V, Σ _ : Fintype V, Face K 3

private abbrev MatrixRow (p : MatrixParameters) : Type :=
  match p with
  | ⟨_, _, K, B, _, _⟩ => SurvivingTriangle K B

private abbrev MatrixSignature := signature MatrixParameters MatrixRow (fun _ => ℤ)

private noncomputable def coefficient (p : MatrixParameters) : MatrixRow p → ℤ :=
  match p with
  | ⟨V, order, K, B, finite, s⟩ => fun t => @projectedBoundaryMatrix V order K B finite t s

private noncomputable def coefficients : Realization MatrixSignature :=
  realize MatrixSignature (fun _ p t => coefficient p t) (fun e => nomatch e)

private def erasedCoefficients : Realization MatrixSignature :=
  realize MatrixSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev matrixArena : Arena where
  signature := MatrixSignature
  Law R := ∀ {V : Type} [order : LinearOrder V] (K B : PreAbstractSimplicialComplex V)
    [finite : Fintype V] (t : SurvivingTriangle K B) (s : Face K 3),
    R.readout () ⟨V, order, K, B, finite, s⟩ t =
      ∑ j : Fin 4, if (deletedTriangle K s j).val = t.val then (-1 : ℤ) ^ (j : ℕ) else 0

private theorem erasedCoefficients_rejected : ¬ matrixArena.Law erasedCoefficients := by
  intro h
  have hz := h full ⊥ (row 0) tetrahedron
  have he := projectedBoundaryMatrix_apply full ⊥ (row 0) tetrahedron
  have hs := projectedBoundaryMatrix_deleted full ⊥ tetrahedron 0 (row 0) rfl
  exact Int.one_ne_zero (by
    simpa [erasedCoefficients, realize] using (hs.symm.trans he).trans hz.symm)

private theorem coefficients_vary : ObservationalDependence MatrixSignature coefficients := by
  rintro ⟨⟩
  refine ⟨⟨Fin 4, inferInstance, full, ⊥, inferInstance, tetrahedron⟩, row 0, row 1, ?_⟩
  change projectedBoundaryMatrix full ⊥ (row 0) tetrahedron ≠
    projectedBoundaryMatrix full ⊥ (row 1) tetrahedron
  rw [projectedBoundaryMatrix_deleted full ⊥ tetrahedron 0 (row 0) rfl,
    projectedBoundaryMatrix_deleted full ⊥ tetrahedron 1 (row 1) rfl]
  decide

noncomputable def matrixEvidence :
    Registration matrixArena (type_of% @projectedBoundaryMatrix_apply) where
  actual := coefficients
  bridge := Iff.rfl
  variation := ⟨@projectedBoundaryMatrix_apply, erasedCoefficients, erasedCoefficients_rejected⟩
  sensitivity :=
    sensitivity matrixArena.Law coefficients erasedCoefficients erasedCoefficients_rejected
  dependence := coefficients_vary

noncomputable def matrixRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@projectedBoundaryMatrix_apply) (Realization MatrixSignature) Unit Unit where
  unitName := `BipartiteLadder.FourDeletionCokernel.projectedBoundaryMatrix_apply.audit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.LadderCut.FourDeletionBoundaryMatrix.matrixEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨matrixArena⟩
  objectArena := .source ⟨matrixArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source matrixArena ⟨matrixEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MatrixSignature (fun _ p t => coefficient p t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.LadderCut.FourDeletionBoundaryMatrix
    definition := none
    coordinates := #[0, 2, 3, 6]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.LadderCut.FourDeletionBoundaryMatrix
