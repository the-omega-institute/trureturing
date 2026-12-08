import D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastCapacity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastCapacity

open _root_.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastCapacity
open _root_.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastTransport (Table step)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature :=
  SingleDependentReadout.signature Table (fun _ => ℝ) (fun _ => ℝ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ P t => phaseMean (step P t) - phaseMean P) (fun e => nomatch e)

private def constantZero : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (P : Table) (t : ℝ), r.readout () P t = t * (16/5 : ℝ)

private theorem rejects_zero : ¬ arena.Law constantZero := by
  intro h
  have test := h (fun _ _ => 0) 1
  change (0 : ℝ) = 1 * (16/5 : ℝ) at test
  norm_num at test

private theorem step_dependence :
    phaseMean (step (fun _ _ => 0) 0) - phaseMean (fun _ _ => 0) ≠
    phaseMean (step (fun _ _ => 0) 1) - phaseMean (fun _ _ => 0) := by
  rw [step_contrast, step_contrast]
  norm_num

noncomputable def source : Registration arena (type_of% @step_contrast) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨step_contrast, constantZero, rejects_zero⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual constantZero rejects_zero
  dependence := by
    rintro ⟨⟩
    exact ⟨fun _ _ => 0, 0, 1, step_dependence⟩

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@step_contrast) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastCapacity.step_contrast.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastCapacity.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ P t => phaseMean (step P t) - phaseMean P) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastCapacity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress.SharedContrastCapacity
