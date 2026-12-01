import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.SetFamily.FicarraNormality
import Mathlib.Algebra.Field.ULift

/-! The facet map and the integral-hole predicate are observed on their actual
source domains. The laws retain the entire field-parametric conclusions. -/

namespace Reg.D5.S3.Combinatorics.SetFamily.FicarraNormality

open _root_.D5.S3.Combinatorics.SetFamily.FicarraNormality
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section
universe u

namespace Counterexample

abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Set Point) (fun _ => Set Point)

def actual : Realization signature :=
  realize signature (fun _ _ M => maximalFaces M) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (K : Type u) [Field K],
    IsComponentwiseDiscretePolymatroid K faces ∧ R.readout () () faces = facets ∧
    (¬ IsIntegrallyClosed (faceAlgebra K)) ∧ (¬ IsIntegrallyClosed (baseAlgebra K)) ∧
    ¬ IsIntegrallyClosed (reesKAlgebra K)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have he : (∅ : Set Point) = facets := (h (ULift.{u} ℚ)).2.1
  have hm : (3, 0) ∈ facets := by simp [facets]
  rw [← he] at hm
  exact hm

def evidence : Registration arena.{u} (type_of% @question43_counterexample.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨question43_counterexample, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro i
    refine ⟨(), faces, ∅, ?_⟩
    intro h
    change maximalFaces faces = maximalFaces ∅ at h
    have hm : (3,0) ∈ maximalFaces faces := by
      rw [(@question43_counterexample ℚ _).2.1]
      simp [facets]
    rw [h] at hm
    exact hm.1

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@question43_counterexample.{u}) (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.SetFamily.FicarraNormality.question43_counterexample.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.FicarraNormality.Counterexample.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ M => maximalFaces M) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.FicarraNormality
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end Counterexample

private abbrev FieldData := Σ K : Type u, Field K

abbrev holeSignature : Signature where
  Params := FieldData.{u}
  State p := letI := p.2; Ambient p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Prop
  Anchor := Empty
  finiteAnchor := inferInstance

def faceActual : Realization holeSignature.{u} :=
  realize holeSignature (fun _ p r => letI := p.2; HasIntegralHole (faceAlgebra p.1) r)
    (fun e => nomatch e)

def reesActual : Realization holeSignature.{u} :=
  realize holeSignature (fun _ p r => letI := p.2; HasIntegralHole (reesKAlgebra p.1) r)
    (fun e => nomatch e)

def holeRejected : Realization holeSignature.{u} :=
  realize holeSignature (fun _ _ _ => False) (fun e => nomatch e)

abbrev faceArena : Arena where
  signature := holeSignature.{u}
  Law R := ∀ (K : Type u) [field : Field K],
    R.readout () ⟨K, field⟩ (xyt K (2,3) 1) ∧
      HasIntegralHole (baseAlgebra K) (xyt K (2,3) 1)

abbrev reesArena : Arena where
  signature := holeSignature.{u}
  Law R := ∀ (K : Type u) [field : Field K],
    R.readout () ⟨K, field⟩ (xyt K (1,5) 1)

private theorem faceRejectedLaw : ¬ faceArena.{u}.Law holeRejected := by
  intro h
  exact (h (ULift.{u} ℚ)).1

private theorem reesRejectedLaw : ¬ reesArena.{u}.Law holeRejected := by
  intro h
  exact h (ULift.{u} ℚ)

def faceEvidence : Registration faceArena.{u} (type_of% @face_base_integral_holes.{u}) where
  actual := faceActual
  bridge := Iff.rfl
  variation := ⟨face_base_integral_holes, holeRejected, faceRejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity faceArena.Law faceActual
    holeRejected faceRejectedLaw
  dependence := by
    intro i
    let K := ULift.{u} ℚ
    refine ⟨⟨K, inferInstance⟩, xyt K (2,3) 1, 0, ?_⟩
    change HasIntegralHole (faceAlgebra K) (xyt K (2,3) 1) ≠ HasIntegralHole (faceAlgebra K) 0
    intro h
    have hzero := h ▸ (face_base_integral_holes K).1
    exact hzero.1 (zero_mem _)

def reesEvidence : Registration reesArena.{u} (type_of% @rees_integral_hole.{u}) where
  actual := reesActual
  bridge := Iff.rfl
  variation := ⟨rees_integral_hole, holeRejected, reesRejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity reesArena.Law reesActual
    holeRejected reesRejectedLaw
  dependence := by
    intro i
    let K := ULift.{u} ℚ
    refine ⟨⟨K, inferInstance⟩, xyt K (1,5) 1, 0, ?_⟩
    change HasIntegralHole (reesKAlgebra K) (xyt K (1,5) 1) ≠ HasIntegralHole (reesKAlgebra K) 0
    intro h
    have hzero := h ▸ rees_integral_hole K
    exact hzero.1 (zero_mem _)

def faceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@face_base_integral_holes.{u}) (Realization holeSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SetFamily.FicarraNormality.face_base_integral_holes.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.FicarraNormality.faceEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨faceArena.{u}⟩
  objectArena := .source ⟨faceArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source faceArena.{u} ⟨faceEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize holeSignature
    (fun _ p r => letI := p.2; HasIntegralHole (faceAlgebra p.1) r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.FicarraNormality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

def reesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@rees_integral_hole.{u}) (Realization holeSignature.{u}) Unit Unit where
  unitName := `D5.S3.Combinatorics.SetFamily.FicarraNormality.rees_integral_hole.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.FicarraNormality.reesEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨reesArena.{u}⟩
  objectArena := .source ⟨reesArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source reesArena.{u} ⟨reesEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize holeSignature
    (fun _ p r => letI := p.2; HasIntegralHole (reesKAlgebra p.1) r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.FicarraNormality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end
end Reg.D5.S3.Combinatorics.SetFamily.FicarraNormality
