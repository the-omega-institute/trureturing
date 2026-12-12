import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
import Reg.Support.SingleDependentReadout

/-! Observe the actual weighted action of the three free path lifts. -/

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction

open _root_.D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev actionSignature := signature Unit (fun _ => PathLifts) (fun _ => ℝ)

private def actionActual : Realization actionSignature :=
  realize actionSignature (fun _ _ s => fixedAction3432 s) (fun e => nomatch e)

private def actionBad : Realization actionSignature :=
  realize actionSignature (fun _ _ _ => -1) (fun e => nomatch e)

private abbrev actionArena : Arena where
  signature := actionSignature
  Law R := ∀ s : PathLifts,
    let value := R.readout () () s
    (10603 / 15600 : ℝ) ≤ value ∧
      (value = 10603 / 15600 ↔
        sameRotation s.u witnessU ∧ sameRotation s.v witnessV ∧ sameRotation s.w witnessW)

private theorem actionBad_fails : ¬ actionArena.Law actionBad := by
  intro law
  have h : (10603 / 15600 : ℝ) ≤ -1 := (law ⟨pinA, pinA, pinA⟩).1
  norm_num at h

private theorem actionChanges :
    fixedAction3432 ⟨witnessU, witnessV, witnessW⟩ ≠ fixedAction3432 ⟨pinA, pinA, pinA⟩ := by
  simpa only [fixedAction3432, fixedAction3432_witness_value, fixedAction3432_coincident_value]
    using (by norm_num : (10603 / 15600 : ℝ) ≠ 576 / 625)

def actionEvidence : Registration actionArena (type_of% @fixedAction3432_global_minimum) where
  actual := actionActual
  bridge := Iff.rfl
  variation := ⟨fixedAction3432_global_minimum, actionBad, actionBad_fails⟩
  sensitivity := sensitivity actionArena.Law actionActual actionBad actionBad_fails
  dependence := fun _ => ⟨(), ⟨witnessU, witnessV, witnessW⟩, ⟨pinA, pinA, pinA⟩, actionChanges⟩

def actionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixedAction3432_global_minimum) (Realization actionSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction.fixedAction3432_global_minimum.__information_unit
  realizationName := ``actionEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨actionArena⟩
  objectArena := .source ⟨actionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source actionArena ⟨actionEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize actionSignature (fun _ _ s => fixedAction3432 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev acuteActionArena : Arena where
  signature := actionSignature
  Law R := ∀ (s : PathLifts) (_ : middleSeparation s ≤ pinSeparation),
    let value := R.readout () () s
    (10603 / 15600 : ℝ) ≤ value ∧
      (value = 10603 / 15600 ↔
        sameRotation s.u witnessU ∧ sameRotation s.v witnessV ∧ sameRotation s.w witnessW)

private theorem coincident_is_acute :
    middleSeparation ⟨pinA, pinA, pinA⟩ ≤ pinSeparation := by
  open scoped Quaternion InnerProductSpace in
  have h : middleSeparation ⟨pinA, pinA, pinA⟩ = 0 := by
    unfold middleSeparation PositiveWeightComparison.projectiveAngle
    rw [real_inner_self_eq_norm_sq, Omega.Geometry.UnitQuaternion.norm_coe]
    norm_num
  rw [h]
  exact optimalSeparation_pos.le.trans optimalSeparation_lt_pinSeparation.le

private theorem acuteActionBad_fails : ¬ acuteActionArena.Law actionBad := by
  intro law
  have h : (10603 / 15600 : ℝ) ≤ -1 :=
    (law ⟨pinA, pinA, pinA⟩ coincident_is_acute).1
  norm_num at h

def acuteActionEvidence :
    Registration acuteActionArena (type_of% @fixedAction3432_acute_minimum) where
  actual := actionActual
  bridge := Iff.rfl
  variation := ⟨fixedAction3432_acute_minimum, actionBad, acuteActionBad_fails⟩
  sensitivity := sensitivity acuteActionArena.Law actionActual actionBad acuteActionBad_fails
  dependence := actionEvidence.dependence

def acuteActionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fixedAction3432_acute_minimum) (Realization actionSignature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction.fixedAction3432_acute_minimum.__information_unit
  realizationName := ``acuteActionEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨acuteActionArena⟩
  objectArena := .source ⟨acuteActionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source acuteActionArena ⟨acuteActionEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize actionSignature (fun _ _ s => fixedAction3432 s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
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
end Reg.D5.S3.Geometry.UnitQuaternions.PinnedSpinLinkAction
