import D5.S3.Quantum.AURICOmega.SheetBeat.PellLastPinchEnvelope
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLastPinchEnvelope

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ s n => n * (2 + s)^2) (fun a => nomatch a)

private def shifted : Realization signature :=
  realize signature (fun _ s n => n * (2 + s)^2 + 1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {r s n : ℝ}, 0 ≤ r → r ≤ 1 → 0 < s → s ≤ 2 → n ≤ 2 * r → n ≤ s →
    R.readout () s n ≤ 4 * s * (1 + r)^2

private theorem shiftedFails : ¬ arena.Law shifted := by
  intro h
  have bad := h (r := 1/2) (s := 1) (n := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) le_rfl
  change (1 : ℝ) * (2 + 1)^2 + 1 ≤ 4 * 1 * (1 + 1/2)^2 at bad
  norm_num at bad

private theorem actualDepends : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 0, 1, ?_⟩
  change (0 : ℝ) * (2 + 1)^2 ≠ 1 * (2 + 1)^2
  norm_num

def sourceRegistration : Registration arena (type_of% (@pellLastPinchEnvelope)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pellLastPinchEnvelope, shifted, shiftedFails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity _ _ _ shiftedFails
  dependence := actualDepends

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pellLastPinchEnvelope) (Realization signature) Unit Unit where
  unitName := .str ``sourceRegistration "unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ s n => n * (2 + s)^2) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellLastPinchEnvelope
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellLastPinchEnvelope
