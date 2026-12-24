import D5.S3.Analytic.RecordLinkedTidalTrace
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! The record-dependent gain bound determines the sharp trace amplification. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.RecordLinkedTidalTrace
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Analytic.RecordLinkedTidalTrace

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ c => 1 + c) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ c coefficient : ℝ,
    let amplification := R.readout () () c
    mixingLaw c coefficient ↔ 0 ≤ c ∧ c ≤ 1 ∧ coefficient = amplification

private abbrev arena : Arena := ⟨signature, law⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have hbad := bad 1 1
  change mixingLaw 1 1 ↔ 0 ≤ (1 : ℝ) ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ) = 1 at hbad
  have h := (sharp_record_linked_tidal_trace 1 1).mp (hbad.mpr (by norm_num))
  norm_num at h

def source : Registration arena (type_of% @sharp_record_linked_tidal_trace) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sharp_record_linked_tidal_trace, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    change (1 : ℝ) + 0 ≠ 1 + 1
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_record_linked_tidal_trace) (Realization signature) Unit Unit where
  unitName := `RecordLinkedTidalTrace.sharp_record_linked_tidal_trace.__information_unit
  realizationName := `Reg.D5.S3.Analytic.RecordLinkedTidalTrace.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => 1 + c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.RecordLinkedTidalTrace
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.RecordLinkedTidalTrace
