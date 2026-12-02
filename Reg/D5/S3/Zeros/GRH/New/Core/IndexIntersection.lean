import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Zeros.GRH.New.Core.IndexIntersection
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Zeros.GRH.New.Core.IndexIntersection

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open GRHIndexIntersection

set_option autoImplicit false
noncomputable section
universe u

abbrev Params := Σ O : Type u, Σ _ : CommRing O, ℕ

abbrev signature : Signature where
  Params := Params.{u}
  State p := Matrix (Fin p.2.2) (Fin p.2.2) p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := p.1
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature.{u} :=
  realize signature (fun _ p d ↦ by letI := p.2.1; exact Matrix.det d)
    (fun e ↦ nomatch e)

def rejected : Realization signature.{u} :=
  realize signature (fun _ p _ ↦ by letI := p.2.1; exact 0)
    (fun e ↦ nomatch e)

abbrev arena : Arena where
  signature := signature.{u}
  Law r := ∀ {O : Type u} [CommRing O] [IsDomain O] [ValuationRing O]
    {n : ℕ} (d : Matrix (Fin n) (Fin n) O) (z : O),
      IndexDvd (⊤ : Submodule O (Fin n → O)) d.mulVecLin.range z ↔
        r.readout () ⟨O, inferInstance, n⟩ d ∣ z

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  have hx := (h (1 : Matrix (Fin 1) (Fin 1) (ULift.{u} ℚ)) 1).1
    ((indexDvd_matrix_range_iff (1 : Matrix (Fin 1) (Fin 1) (ULift.{u} ℚ)) 1).2 (by simp))
  change (0 : ULift.{u} ℚ) ∣ 1 at hx
  simpa using hx

private theorem dependence : ObservationalDependence signature.{u} actual := by
  intro role
  refine ⟨⟨ULift.{u} ℚ, inferInstance, 1⟩, 0, 1, ?_⟩
  change Matrix.det (0 : Matrix (Fin 1) (Fin 1) (ULift.{u} ℚ)) ≠ Matrix.det 1
  norm_num

def source_registration : Registration arena.{u}
    (type_of% @GRHIndexIntersection.indexDvd_matrix_range_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@GRHIndexIntersection.indexDvd_matrix_range_iff.{u}, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, rejected_law⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@GRHIndexIntersection.indexDvd_matrix_range_iff.{u})
      (Realization signature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Zeros.GRH.New.Core.IndexIntersection.unit
  realizationName := `Reg.D5.S3.Zeros.GRH.New.Core.IndexIntersection.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source_registration.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ p d ↦ by letI := p.2.1; exact Matrix.det d) (fun e ↦ nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Zeros.GRH.New.Core.IndexIntersection
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Zeros.GRH.New.Core.IndexIntersection
