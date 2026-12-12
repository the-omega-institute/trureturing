import D5.S3.Quantum.Measurement.ScalarField.SignedPointerFeedback
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Tactic.NormNum

/-! The single-pass error guarantee depends on the feedback norm. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.SignedPointerFeedback
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Quantum.Measurement.ScalarField.SignedPointerFeedback

universe u
noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ η => η ^ 3 / (1 - η ^ 2)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (M : Realization signature) : Prop :=
  ∀ (η : ℝ) {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (K : E →L[ℝ] E) (c : E), ‖K‖ ≤ η → η < 1 →
    let coefficient := M.readout () () η
    ∃ C P : E,
      (∀ D Q : E, (D = c + K Q ∧ Q = K D) ↔ D = C ∧ Q = P) ∧
      (∀ D Q : E, (D = c - K Q ∧ Q = -(K D)) ↔ D = C ∧ Q = -P) ∧
      ‖P - K c‖ ≤ coefficient * ‖c‖ ∧ ‖K c‖ / (1 + η ^ 2) ≤ ‖P‖

private abbrev arena : Arena := ⟨signature, law.{u}⟩

private theorem erased_fails : ¬ (arena.{u}).Law erased := by
  intro bad
  let K : ULift.{u, 0} ℝ →L[ℝ] ULift.{u, 0} ℝ :=
    (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ULift.{u, 0} ℝ)
  have hK : ‖K‖ ≤ (1 / 2 : ℝ) := by
    change ‖(1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (ULift.{u, 0} ℝ)‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : 0 ≤ (1 / 2 : ℝ))]
    exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  obtain ⟨C, P, hplus, _, herr, _⟩ := bad (1 / 2) K (ULift.up 1) hK (by norm_num)
  have hsol : (ULift.up (4 / 3 : ℝ) : ULift.{u, 0} ℝ) = ULift.up 1 + K (ULift.up (2 / 3)) ∧
      (ULift.up (2 / 3 : ℝ) : ULift.{u, 0} ℝ) = K (ULift.up (4 / 3)) := by
    constructor <;> apply ULift.down_injective <;> norm_num [K, ULift.smul_down, ULift.add_down]
  rw [← ((hplus (ULift.up (4 / 3)) (ULift.up (2 / 3))).mp hsol).2] at herr
  change ‖(2 / 3 : ℝ) - 1 / 2 * 1‖ ≤ 0 * ‖(1 : ℝ)‖ at herr
  norm_num [Real.norm_eq_abs] at herr

def source : Registration arena.{u} (type_of% @signed_pointer_feedback.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@signed_pointer_feedback.{u}, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    (arena.{u}).Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), 0, 1 / 2, ?_⟩
    change (0 : ℝ) ^ 3 / (1 - 0 ^ 2) ≠ (1 / 2 : ℝ) ^ 3 / (1 - (1 / 2) ^ 2)
    norm_num

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@signed_pointer_feedback.{u}) (Realization signature) Unit Unit where
  unitName := `SignedPointerFeedback.signed_pointer_feedback.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Measurement.ScalarField.SignedPointerFeedback.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ η => η ^ 3 / (1 - η ^ 2)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Measurement.ScalarField.SignedPointerFeedback
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Measurement.ScalarField.SignedPointerFeedback
