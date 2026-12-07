import D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The left coefficient curve in the uniqueness law changes with the weight sequence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion

open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion
open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition (multiplicityProfile)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ → ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ w => multiplicityCoefficient w) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {w v : ℕ → ℝ}, (∀ n, 0 ≤ w n) → (∀ n, 0 ≤ v n) →
    Summable (fun n : ℕ => (n + 1 : ℝ) * w n) →
    Summable (fun n : ℕ => (n + 1 : ℝ) * v n) →
    EqOn (R.readout () () w) (multiplicityCoefficient v) (Icc 0 1) → w = v

private def unitWeights (n : ℕ) : ℝ := if n = 0 then 1 else 0

private theorem unitWeights_nonneg (n : ℕ) : 0 ≤ unitWeights n := by
  unfold unitWeights
  split <;> norm_num

private theorem unitWeights_firstMoment : Summable (fun n : ℕ => (n + 1 : ℝ) * unitWeights n) := by
  refine (hasSum_single (f := fun n : ℕ => (n + 1 : ℝ) * unitWeights n) 0
    (fun n hn => ?_)).summable
  simp [unitWeights, hn]

private theorem zero_coefficient (k : ℝ) : multiplicityCoefficient (fun _ => 0) k = 0 := by
  simp [multiplicityCoefficient, multiplicityProfile]

private theorem unit_coefficient_at_zero : multiplicityCoefficient unitWeights 0 = 4 * Real.pi := by
  simp [multiplicityCoefficient, multiplicityProfile]
  rw [tsum_eq_single 0]
  · simp [unitWeights]
  · intro n hn
    simp [unitWeights, hn]

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have heq : EqOn (rejected.readout () () unitWeights) (multiplicityCoefficient (fun _ => 0))
      (Icc 0 1) := by
    intro k _
    change 0 = multiplicityCoefficient (fun _ => 0) k
    exact (zero_coefficient k).symm
  have hbad := h unitWeights_nonneg (fun _ => le_rfl) unitWeights_firstMoment (by simp) heq
  exact (one_ne_zero : (1 : ℝ) ≠ 0) (by simpa [unitWeights] using congrFun hbad 0)

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), unitWeights, (fun _ => 0), ?_⟩
  intro h
  have heq : multiplicityCoefficient unitWeights 0 = multiplicityCoefficient (fun _ => 0) 0 :=
    congrFun h 0
  rw [unit_coefficient_at_zero, zero_coefficient] at heq
  linarith [Real.pi_pos]

def family : Registration arena (type_of% @weights_eq_of_coefficient_eq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weights_eq_of_coefficient_eq, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weights_eq_of_coefficient_eq) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion.weights_eq_of_coefficient_eq.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "fn", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion
