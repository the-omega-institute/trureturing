import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BadNumeratorHeight

namespace Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BadNumeratorHeight

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity (output)
open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BadNumeratorHeight
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

private abbrev signature :=
  SingleDependentReadout.signature ℚ (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ z x => output x z (false, 0) (true, 0)) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (x z : ℚ), r.readout () z x = x / 8

private theorem rejects_zero : ¬ arena.Law constantZero := by
  intro h
  have impossible : (0 : ℚ) = 1 / 8 := h 1 0
  norm_num at impossible

private theorem readings_differ :
    output 0 0 (false, 0) (true, 0) ≠ output 1 0 (false, 0) (true, 0) := by
  rw [cross_entry, cross_entry]
  norm_num

def family : Registration arena (type_of% (@cross_entry)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cross_entry, constantZero, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_zero
  dependence := by
    rintro ⟨⟩
    exact ⟨0, 0, 1, readings_differ⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cross_entry) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BadNumeratorHeight.cross_entry.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BadNumeratorHeight.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ z x => output x z (false, 0) (true, 0)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BadNumeratorHeight
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64BadNumeratorHeight
