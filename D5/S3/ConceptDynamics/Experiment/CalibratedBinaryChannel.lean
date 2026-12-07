/- GID: D5/S3/ConceptDynamics/Experiment/CalibratedBinaryChannel
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Experiment/CalibratedBinaryChannel
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Extreme calibrated rates determine the exact shared binary-channel criterion. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Exact feasibility for two finite detector laws mediated by a binary record. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.ConceptDynamics.Experiment.CalibratedBinaryChannel

def ProbabilityLaw {I : Type*} [Fintype I] (mass : I → ℝ) : Prop :=
  (∀ i, 0 ≤ mass i) ∧ ∑ i, mass i = 1

def mix {I : Type*} (rate : ℝ) (zero one : I → ℝ) (i : I) : ℝ :=
  (1 - rate) * zero i + rate * one i

/-- Feasibility for ordered rates inside the calibration bounds is equivalent to
the bin inequalities for the extreme pair. The converse attains those rates. -/
theorem feasible_iff {I : Type*} [Fintype I] (high low : I → ℝ)
    (high_law : ProbabilityLaw high) (low_law : ProbabilityLaw low)
    (lo hi : ℝ) (lo_nonnegative : 0 ≤ lo) (ordered : lo < hi) (hi_at_most_one : hi ≤ 1) :
    (∃ (pL pH : ℝ) (zero one : I → ℝ),
      lo ≤ pL ∧ pL ≤ pH ∧ pH ≤ hi ∧ ProbabilityLaw zero ∧ ProbabilityLaw one ∧
      (∀ i, high i = mix pH zero one i) ∧ (∀ i, low i = mix pL zero one i)) ↔
    ∀ i, lo * high i ≤ hi * low i ∧ (1 - hi) * low i ≤ (1 - lo) * high i := by
  constructor
  · rintro ⟨pL, pH, zero, one, hlo, hp, hhi, hz, ho, hh, hl⟩ i
    have pL0 : 0 ≤ pL := lo_nonnegative.trans hlo
    have pH1 : pH ≤ 1 := hhi.trans hi_at_most_one
    have hi0 : 0 ≤ hi := lo_nonnegative.trans ordered.le
    have slope : lo * pH ≤ hi * pL := calc
      _ ≤ lo * hi := mul_le_mul_of_nonneg_left hhi lo_nonnegative
      _ = hi * lo := mul_comm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hlo hi0
    have intercept : lo * (1 - pH) ≤ hi * (1 - pL) :=
      (mul_le_mul_of_nonneg_left (by linarith) lo_nonnegative).trans
        (mul_le_mul_of_nonneg_right ordered.le (by linarith [hp, pH1]))
    have slope' : (1 - hi) * pL ≤ (1 - lo) * pH :=
      (mul_le_mul_of_nonneg_left hp (by linarith)).trans
        (mul_le_mul_of_nonneg_right (by linarith [ordered.le]) (pL0.trans hp))
    have intercept' : (1 - hi) * (1 - pL) ≤ (1 - lo) * (1 - pH) := calc
      _ ≤ (1 - hi) * (1 - lo) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ ≤ _ := by
        rw [mul_comm (1 - hi)]
        exact mul_le_mul_of_nonneg_left (by linarith) (by linarith [ordered.le])
    rw [hh i, hl i]
    unfold mix
    exact ⟨by
      nlinarith [mul_le_mul_of_nonneg_right slope (ho.1 i),
        mul_le_mul_of_nonneg_right intercept (hz.1 i)], by
      nlinarith [mul_le_mul_of_nonneg_right slope' (ho.1 i),
        mul_le_mul_of_nonneg_right intercept' (hz.1 i)]⟩
  · intro h
    have gap : 0 < hi - lo := sub_pos.mpr ordered
    let zero : I → ℝ := fun i => (hi * low i - lo * high i) / (hi - lo)
    let one : I → ℝ := fun i => ((1-lo) * high i - (1-hi) * low i) / (hi - lo)
    have hz : ProbabilityLaw zero := by
      refine ⟨fun i => div_nonneg (sub_nonneg.mpr (h i).1) gap.le, ?_⟩
      simp only [zero, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        high_law.2, low_law.2, mul_one]
      simpa only [div_eq_mul_inv] using div_self (ne_of_gt gap)
    have ho : ProbabilityLaw one := by
      refine ⟨fun i => div_nonneg (sub_nonneg.mpr (h i).2) gap.le, ?_⟩
      simp only [one, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum,
        high_law.2, low_law.2, mul_one]
      rw [show 1 - lo - (1 - hi) = hi - lo by ring]
      simpa only [div_eq_mul_inv] using div_self (ne_of_gt gap)
    refine ⟨lo, hi, zero, one, le_rfl, ordered.le, le_rfl, hz, ho, ?_, ?_⟩
    all_goals
      intro i
      unfold mix zero one
      field_simp [ne_of_gt gap] <;> ring

end D5.S3.ConceptDynamics.Experiment.CalibratedBinaryChannel
