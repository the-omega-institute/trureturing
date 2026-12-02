import D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentStability
import Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentStability

open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentStability
open _root_.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityInversion (multiplicityCoefficient)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private def firstWeight (n : ℕ) : ℝ :=
  if n = 0 then 1 else 0

private def mixedWeight (n : ℕ) : ℝ :=
  if n = 0 then 3 / 4 else if n = 1 then 1 / 4 else 0

private theorem firstWeight_nonneg (n : ℕ) : 0 ≤ firstWeight n := by
  unfold firstWeight
  split <;> norm_num

private theorem mixedWeight_nonneg (n : ℕ) : 0 ≤ mixedWeight n := by
  unfold mixedWeight
  split
  · norm_num
  · split <;> norm_num

private theorem firstWeight_cutoff {n : ℕ} (h : 2 ≤ n) : firstWeight n = 0 := by
  simp [firstWeight, show n ≠ 0 by omega]

private theorem mixedWeight_cutoff {n : ℕ} (h : 2 ≤ n) : mixedWeight n = 0 := by
  simp [mixedWeight, show n ≠ 0 by omega, show n ≠ 1 by omega]

private theorem sum_firstWeight : (∑' n, firstWeight n) = 1 := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ, firstWeight]
  · intro n hn
    exact firstWeight_cutoff (Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh)))

private theorem sum_mixedWeight : (∑' n, mixedWeight n) = 1 := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ, mixedWeight]
  · intro n hn
    exact mixedWeight_cutoff (Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh)))

private theorem firstWeight_second_summable :
    Summable (fun n : ℕ => (n + 1 : ℝ)^2 * firstWeight n) := by
  apply summable_of_ne_finset_zero (s := Finset.range 2)
  intro n hn
  rw [firstWeight_cutoff (Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh))), mul_zero]

private theorem mixedWeight_second_summable :
    Summable (fun n : ℕ => (n + 1 : ℝ)^2 * mixedWeight n) := by
  apply summable_of_ne_finset_zero (s := Finset.range 2)
  intro n hn
  rw [mixedWeight_cutoff (Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh))), mul_zero]

private theorem firstWeight_second_bound :
    (∑' n : ℕ, (n + 1 : ℝ)^2 * firstWeight n) ≤ 2 := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ, firstWeight]
  · intro n hn
    rw [firstWeight_cutoff (Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh))), mul_zero]

private theorem mixedWeight_second_bound :
    (∑' n : ℕ, (n + 1 : ℝ)^2 * mixedWeight n) ≤ 2 := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ, mixedWeight]
  · intro n hn
    rw [mixedWeight_cutoff (Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh))), mul_zero]

private theorem distance_witness :
    (∑' n : ℕ, (n + 1 : ℝ) * |firstWeight n - mixedWeight n|) = 3 / 4 := by
  rw [tsum_eq_sum (s := Finset.range 2)]
  · norm_num [Finset.sum_range_succ, firstWeight, mixedWeight]
  · intro n hn
    have h : 2 ≤ n := Nat.le_of_not_gt (fun hh => hn (Finset.mem_range.mpr hh))
    rw [firstWeight_cutoff h, mixedWeight_cutoff h]
    simp

private def stabilityLaw (obs : (ℕ → ℝ) → ℝ → ℝ) : Prop :=
  ∀ (q : ℕ), 2 ≤ q →
  ∃ A δ₀ : ℝ, 0 < A ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
    ∀ (w v : ℕ → ℝ), (∀ n, 0 ≤ w n) → (∀ n, 0 ≤ v n) →
      (∑' n, w n) = 1 → (∑' n, v n) = 1 →
      Summable (fun n : ℕ => (n + 1 : ℝ)^q * w n) →
      Summable (fun n : ℕ => (n + 1 : ℝ)^q * v n) →
      (∑' n : ℕ, (n + 1 : ℝ)^q * w n) ≤ 2 →
      (∑' n : ℕ, (n + 1 : ℝ)^q * v n) ≤ 2 →
      ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
        (∀ k ∈ Icc (0 : ℝ) 1, |obs w k - obs v k| ≤ δ) →
        (∑' n : ℕ, (n + 1 : ℝ) * |w n - v n|) ≤
          A / (Real.log (1 / δ))^(q - 1)

private theorem constant_rejected : ¬ stabilityLaw (fun _ _ => 0) := by
  intro law
  obtain ⟨A, δ₀, hA, hδ₀, _, h⟩ := law 2 le_rfl
  let δ := min δ₀ (Real.exp (-(4 * A + 1)))
  have hδ : 0 < δ := lt_min hδ₀ (Real.exp_pos _)
  have hsmall : δ ≤ δ₀ := min_le_left _ _
  have hlog : 4 * A + 1 ≤ Real.log (1 / δ) := by
    have hcomp := Real.log_le_log hδ (min_le_right δ₀ (Real.exp (-(4 * A + 1))))
    rw [Real.log_exp] at hcomp
    simp only [one_div, Real.log_inv]
    linarith
  have he := h firstWeight mixedWeight firstWeight_nonneg mixedWeight_nonneg
    sum_firstWeight sum_mixedWeight firstWeight_second_summable mixedWeight_second_summable
    firstWeight_second_bound mixedWeight_second_bound δ hδ hsmall (by simp [hδ.le])
  rw [distance_witness] at he
  norm_num only [Nat.reduceSub, pow_one] at he
  have hpos : 0 < Real.log (1 / δ) := by linarith
  nlinarith [(le_div_iff₀ hpos).mp he]

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ → ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ w => multiplicityCoefficient w) (fun e => nomatch e)

private def constant : Realization signature :=
  realize signature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := stabilityLaw (R.readout () ())

def family : Registration arena (type_of% @bounded_moment_coefficient_stability) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨bounded_moment_coefficient_stability, constant, constant_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual constant constant_rejected
  dependence := _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredMultiplicitySamples.dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bounded_moment_coefficient_stability) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentStability.bounded_moment_coefficient_stability.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentStability.family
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
    owner := `D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentStability
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "domain", "body", "body", "fn", "arg", "arg", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end Reg.D5.S3.Analytic.ShiftedXiPoisson.MultiplicityMomentStability
