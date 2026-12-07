import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.SetFamily.FicarraNormality
import Mathlib.Algebra.Field.ULift

/-! The facet map and the height-one monomial map are observed on their actual
source domains. The laws retain the entire domain-parametric conclusions. -/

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
  Law R := ∀ (K : Type u) [CommRing K] [IsDomain K],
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
      rw [(@question43_counterexample ℚ _ _).2.1]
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
      path := #["body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end Counterexample

private abbrev RingData := Σ K : Type u, CommRing K

abbrev holeSignature : Signature where
  Params := RingData.{u}
  State _ := Point
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := letI := p.2; Ambient p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def holeActual : Realization holeSignature.{u} :=
  realize holeSignature (fun _ p point => letI := p.2; xyt p.1 point 1) (fun e => nomatch e)

def holeRejected : Realization holeSignature.{u} :=
  realize holeSignature (fun _ p _ => letI := p.2; 0) (fun e => nomatch e)

abbrev faceArena : Arena where
  signature := holeSignature.{u}
  Law R := ∀ (K : Type u) [ring : CommRing K] [IsDomain K],
    HasIntegralHole (faceAlgebra K) (R.readout () ⟨K, ring⟩ (2,3)) ∧
      HasIntegralHole (baseAlgebra K) (xyt K (2,3) 1)

abbrev reesArena : Arena where
  signature := holeSignature.{u}
  Law R := ∀ (K : Type u) [ring : CommRing K] [IsDomain K],
    HasIntegralHole (reesKAlgebra K) (R.readout () ⟨K, ring⟩ (1,5))

private theorem faceRejectedLaw : ¬ faceArena.{u}.Law holeRejected := by
  intro h
  exact (h (ULift.{u} ℚ)).1.1 (zero_mem _)

private theorem reesRejectedLaw : ¬ reesArena.{u}.Law holeRejected := by
  intro h
  exact (h (ULift.{u} ℚ)).1 (zero_mem _)

private theorem holeDependence : ObservationalDependence holeSignature.{u} holeActual := by
  intro i
  let K := ULift.{u} ℚ
  refine ⟨⟨K, inferInstance⟩, (2,3), (0,0), ?_⟩
  change xyt K (2,3) 1 ≠ xyt K (0,0) 1
  intro h
  have hz : (0,0) ∈ faces := ⟨(3,0), by simp [facets], by decide⟩
  have hm : xyt K (0,0) 1 ∈ faceAlgebra K := Algebra.subset_adjoin ⟨_, hz, rfl⟩
  exact (face_base_integral_holes K).1.1 (h.symm ▸ hm)

def faceEvidence : Registration faceArena.{u} (type_of% @face_base_integral_holes.{u}) where
  actual := holeActual
  bridge := Iff.rfl
  variation := ⟨face_base_integral_holes, holeRejected, faceRejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity faceArena.Law holeActual
    holeRejected faceRejectedLaw
  dependence := holeDependence

def reesEvidence : Registration reesArena.{u} (type_of% @rees_integral_hole.{u}) where
  actual := holeActual
  bridge := Iff.rfl
  variation := ⟨rees_integral_hole, holeRejected, reesRejectedLaw⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity reesArena.Law holeActual
    holeRejected reesRejectedLaw
  dependence := holeDependence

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
    (fun _ p point => letI := p.2; xyt p.1 point 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.FicarraNormality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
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
    (fun _ p point => letI := p.2; xyt p.1 point 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.FicarraNormality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false }]

end
end Reg.D5.S3.Combinatorics.SetFamily.FicarraNormality
