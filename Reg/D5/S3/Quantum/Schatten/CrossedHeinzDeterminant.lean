import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Schatten.CrossedHeinzDeterminant
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.Schatten.CrossedHeinzDeterminant

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization

open scoped ComplexOrder

noncomputable section

abbrev Mat3 := Matrix (Fin 3) (Fin 3) ℂ

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Mat3) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ M => ‖M.det‖) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {t : ℝ} (_ : 0 < t) (_ : 0 < 1-t) (_ : t ≠ 1/2),
    ∃ A B : Mat3, A.PosSemidef ∧ B.PosSemidef ∧
      ‖(A+B).det‖ < R.readout () () (crossedHeinz t A B)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨A, B, _, _, hgap⟩ := @h (1/4) (by norm_num) (by norm_num) (by norm_num)
  exact (not_lt_of_ge (norm_nonneg ((A+B).det))) hgap

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change ‖(0 : Mat3).det‖ ≠ ‖(1 : Mat3).det‖
  simp

def source_registration :
    Registration arena (type_of% @crossedDeterminantCounterexample) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@crossedDeterminantCounterexample, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@crossedDeterminantCounterexample) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Schatten.CrossedHeinzLogMajorization.crossedDeterminantCounterexample.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Schatten.CrossedHeinzDeterminant.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ M => ‖M.det‖) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Schatten.CrossedHeinzDeterminant
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.Schatten.CrossedHeinzDeterminant
