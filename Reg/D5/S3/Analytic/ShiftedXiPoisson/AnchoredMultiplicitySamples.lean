import D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Changing the coefficient readout can break either sample-count conclusion. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityAbelComposition (multiplicityProfile)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ → ℝ) (fun _ => ℝ → ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ w => multiplicityCoefficient w) (fun e => nomatch e)

def constantReadout (c : ℝ) : Realization signature :=
  realize signature (fun _ _ _ _ => c) (fun e => nomatch e)

theorem zero_coefficient {M : ℕ} (k : ℝ) :
    multiplicityCoefficient (finiteMultiplicityWeights (fun _ : Fin M => 0)) k = 0 := by
  have h : finiteMultiplicityWeights (fun _ : Fin M => (0 : ℝ)) = fun _ => 0 := by
    funext n
    simp [finiteMultiplicityWeights]
  simp [multiplicityCoefficient, multiplicityProfile, h]

private theorem coefficient_at_zero (w : ℕ → ℝ) :
    multiplicityCoefficient w 0 = 4 * Real.pi * (∑' n : ℕ, (n+1 : ℝ) * w n) := by
  simp [multiplicityCoefficient, multiplicityProfile]

theorem dependence : ObservationalDependence signature actual := by
  intro _
  let oneWeight (n : ℕ) : ℝ := if n = 0 then 1 else 0
  refine ⟨(), oneWeight, (fun _ => 0), ?_⟩
  intro h
  have he : multiplicityCoefficient oneWeight 0 = multiplicityCoefficient (fun _ => 0) 0 :=
    congrFun h 0
  have hsum : (∑' n : ℕ, (n+1 : ℝ) * oneWeight n) = 1 := by
    rw [tsum_eq_single 0]
    · simp [oneWeight]
    · intro n hn
      simp [oneWeight, hn]
  rw [coefficient_at_zero, coefficient_at_zero, hsum] at he
  simp at he

namespace Upper

private def arena : Arena where
  signature := signature
  Law R := ∀ {M : ℕ}, 0 < M → ∀ {w v : Fin M → ℝ} {S : Finset ℝ},
    ↑S ⊆ Ioc (0 : ℝ) 1 → S.card = M - 1 →
    R.readout () () (finiteMultiplicityWeights w) 0 =
      multiplicityCoefficient (finiteMultiplicityWeights v) 0 →
    (∀ k ∈ S, multiplicityCoefficient (finiteMultiplicityWeights w) k =
      multiplicityCoefficient (finiteMultiplicityWeights v) k) → w = v

private theorem rejected_law : ¬ arena.Law (constantReadout 0) := by
  intro h
  have hn := h (M := 1) (by decide) (w := fun _ => 1) (v := fun _ => 0)
    (S := ∅) (by simp) (by simp) (zero_coefficient 0).symm (by simp)
  have hz := congrFun hn (0 : Fin 1)
  norm_num at hz

def family : Registration arena (type_of% @anchored_samples_identify) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@anchored_samples_identify, constantReadout 0, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual (constantReadout 0) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@anchored_samples_identify) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples.anchored_samples_identify.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples.Upper.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain",
        "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Upper

namespace Lower

private def arena : Arena where
  signature := signature
  Law R := ∀ {M : ℕ} {S : Finset ℝ}, S.card < M →
    ∃ w v : Fin M → ℝ, w ≠ v ∧ (∀ i, 0 ≤ w i) ∧ (∀ i, 0 ≤ v i) ∧
      ∀ k ∈ S, R.readout () () (finiteMultiplicityWeights w) k =
        multiplicityCoefficient (finiteMultiplicityWeights v) k

private theorem rejected_law : ¬ arena.Law (constantReadout (-1)) := by
  intro h
  obtain ⟨w, v, _, _, hv, he⟩ := h (M := 2) (S := {0}) (by simp)
  have hbad : -1 = multiplicityCoefficient (finiteMultiplicityWeights v) 0 := he 0 (by simp)
  have hv₀ (n : ℕ) : 0 ≤ finiteMultiplicityWeights v n := by
    unfold finiteMultiplicityWeights
    split
    · exact hv _
    · exact le_rfl
  have hnonneg : 0 ≤ multiplicityCoefficient (finiteMultiplicityWeights v) 0 := by
    rw [coefficient_at_zero]
    exact mul_nonneg (by positivity) (tsum_nonneg fun n => mul_nonneg (by positivity) (hv₀ n))
  rw [← hbad] at hnonneg
  norm_num at hnonneg

def family : Registration arena (type_of% @fewer_samples_collision) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@fewer_samples_collision, constantReadout (-1), rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual (constantReadout (-1)) rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@fewer_samples_collision) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples.fewer_samples_collision.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples.Lower.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "arg",
        "arg", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Lower


namespace MomentRecurrence

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => moment (n + 2)) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, (2 * (n + 1 : ℝ)) * R.readout () () n =
    (2 * (n + 1 : ℝ) - 1) * moment (n + 1)

private lemma zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have h₀ := h 0
  change 2 * (↑(0 : ℕ) + 1) * 0 = (2 * (↑(0 : ℕ) + 1) - 1) * moment (0 + 1) at h₀
  norm_num at h₀
  linarith only [h₀, moment_pos (j := 1) (by decide)]

private lemma dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, 1, ?_⟩
  change moment 2 ≠ moment 3
  have h := moment_succ_recurrence 1
  norm_num at h
  intro heq
  linarith only [h, heq, moment_pos (j := 2) (by decide)]

def family : Registration arena (type_of% @moment_succ_recurrence) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@moment_succ_recurrence, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@moment_succ_recurrence) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples.moment_succ_recurrence.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples.MomentRecurrence.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MomentRecurrence

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
