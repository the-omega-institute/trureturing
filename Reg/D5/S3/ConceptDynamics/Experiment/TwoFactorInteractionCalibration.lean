import D5.S3.ConceptDynamics.Experiment.TwoFactorInteractionCalibration
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.SingleDependentReadout

noncomputable section

namespace Reg.D5.S3.ConceptDynamics.Experiment.TwoFactorInteractionCalibration

open _root_.D5.S3.ConceptDynamics.Experiment.TwoFactorInteractionCalibration
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (sensitivity)

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Cells) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ => alternating) (fun e => nomatch e)

def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law readout :=
    ∀ (measurement template bound : Cells) (gain : ℝ) (_nonnegative : ∀ p r, 0 ≤ bound p r),
      (∃ (row col : Bool → ℝ) (err : Cells),
        (∀ p r, measurement p r = row p + col r + gain * template p r + err p r) ∧
        ∀ p r, |err p r| ≤ bound p r) ↔
      |readout.readout () () measurement - gain * alternating template| ≤ errorBudget bound

private def spike : Cells := fun p r => if p && r then 1 else 0

private theorem erased_fails : ¬ arena.Law erased := by
  intro enforce
  have hbound : ∀ p r : Bool, 0 ≤ (fun _ _ : Bool => (0 : ℝ)) p r :=
    fun _ _ => le_refl 0
  have modified := enforce spike (fun _ _ => 0) (fun _ _ => 0) 0 hbound
  have zeroRead :
      |erased.readout () () spike - 0 * alternating (fun _ _ => 0)| ≤
        errorBudget (fun _ _ => 0) := by
    norm_num [erased, realize, errorBudget]
  have original := (feasible_iff spike (fun _ _ => 0) (fun _ _ => 0) 0 hbound).mp
    (modified.mpr zeroRead)
  norm_num [spike, alternating, errorBudget] at original

def family : Registration arena (type_of% (@feasible_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@feasible_iff, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), (fun _ _ => 0), spike, ?_⟩
    norm_num [actual, realize, spike, alternating]

def contrastRegistration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@feasible_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.ConceptDynamics.Experiment.TwoFactorInteractionCalibration.feasible_iff.__information_unit
  realizationName :=
    `Reg.D5.S3.ConceptDynamics.Experiment.TwoFactorInteractionCalibration.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ => alternating) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Experiment.TwoFactorInteractionCalibration
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.ConceptDynamics.Experiment.TwoFactorInteractionCalibration
