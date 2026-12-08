/- GID: D5/S3/Geometry/Lorentz/ClockExpansionScalarKinetic
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/ClockExpansionScalarKinetic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The positive fixed-charge expansion coefficient forces a negative constrained scalar kinetic value. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.ClockExpansionScalarKinetic

noncomputable section

/-- Parameters after the clock square is completed. The trace coefficient is
the one measured by the fixed-clock-charge homogeneous quadratic action. -/
structure Coefficients where
  planckSq : ℝ
  shear : ℝ
  expansion : ℝ
  acceleration : ℝ
  clock : ℝ
  rods : ℝ
  mixing : ℝ

private def lapseCoefficient (p : Coefficients) (k : ℝ) : ℝ :=
  p.planckSq * p.acceleration * k ^ 2

private def shiftGradient (p : Coefficients) : ℝ :=
  (2 / 3) * p.planckSq * (p.shear - p.expansion)

private def lapseStiffness (p : Coefficients) (k : ℝ) : ℝ :=
  p.clock + lapseCoefficient p k

private def lapseShift (p : Coefficients) (k : ℝ) : ℝ :=
  p.clock * p.mixing * k

private def shiftSource (p : Coefficients) (k : ℝ) : ℝ :=
  2 * p.planckSq * p.expansion * k

/-- The shift stiffness after minimizing the lapse. -/
def shiftStiffness (p : Coefficients) (k : ℝ) : ℝ :=
  p.rods + shiftGradient p * k ^ 2 +
    p.clock * lapseCoefficient p k * (p.mixing * k) ^ 2 / lapseStiffness p k

/-- The mixed reference quadratic energy before eliminating lapse and shift.
The three velocities are the metric curvature, rod, and clock velocities. -/
def kinetic (p : Coefficients) (k v rod clock lapse shift : ℝ) : ℝ :=
  let trace := 3 * v - k * shift
  p.planckSq / 3 * (p.shear * (k * shift) ^ 2 - p.expansion * trace ^ 2) +
    (lapseCoefficient p k * lapse ^ 2 +
      p.clock * (clock - lapse + p.mixing * trace) ^ 2 +
      p.rods * (rod - shift) ^ 2) / 2

private theorem lapseCoefficient_nonneg (p : Coefficients) (k : ℝ)
    (hm : 0 < p.planckSq) (hacceleration : 0 < p.acceleration) :
    0 ≤ lapseCoefficient p k := by
  unfold lapseCoefficient
  positivity

private theorem lapseStiffness_pos (p : Coefficients) (k : ℝ)
    (hm : 0 < p.planckSq) (ha : 0 < p.acceleration) (hc : 0 < p.clock) :
    0 < lapseStiffness p k :=
  add_pos_of_pos_of_nonneg hc (lapseCoefficient_nonneg p k hm ha)

private theorem shiftStiffness_pos (p : Coefficients) (k : ℝ)
    (hm : 0 < p.planckSq) (ha : 0 < p.acceleration) (hc : 0 < p.clock)
    (window : |(2 / 3) * p.planckSq * (p.shear - p.expansion)| * k ^ 2 < p.rods) :
    0 < shiftStiffness p k := by
  have haux := lapseCoefficient_nonneg p k hm ha
  have lower := mul_le_mul_of_nonneg_right (neg_abs_le (shiftGradient p)) (sq_nonneg k)
  have leading : 0 < p.rods + shiftGradient p * k ^ 2 := by
    change |shiftGradient p| * k ^ 2 < p.rods at window
    linarith only [window, lower]
  exact add_pos_of_pos_of_nonneg leading (by
    exact div_nonneg (by positivity) (lapseStiffness_pos p k hm ha hc).le)

private theorem auxiliary_squares (p : Coefficients) (k lapse shift : ℝ)
    (hl : lapseStiffness p k ≠ 0) (hs : shiftStiffness p k ≠ 0) :
    kinetic p k 1 0 (-3 * p.mixing) lapse shift =
      -3 * p.planckSq * p.expansion - (shiftSource p k) ^ 2 / (2 * shiftStiffness p k) +
      lapseStiffness p k / 2 * (lapse + lapseShift p k * shift / lapseStiffness p k) ^ 2 +
      shiftStiffness p k / 2 * (shift + shiftSource p k / shiftStiffness p k) ^ 2 := by
  have clock_split : p.clock ^ 2 / lapseStiffness p k +
      p.clock * lapseCoefficient p k / lapseStiffness p k = p.clock := by
    rw [← add_div]
    apply (div_eq_iff hl).2
    unfold lapseStiffness
    ring
  have shift_split :
      shiftStiffness p k + (lapseShift p k) ^ 2 / lapseStiffness p k =
        p.rods + shiftGradient p * k ^ 2 + p.clock * (p.mixing * k) ^ 2 := by
    unfold shiftStiffness lapseShift
    linear_combination (clock_split * (p.mixing * k) ^ 2)
  unfold kinetic
  have e₁ :
      lapseStiffness p k / 2 * (lapse + lapseShift p k * shift / lapseStiffness p k) ^ 2 =
        lapseStiffness p k / 2 * lapse ^ 2 + lapseShift p k * lapse * shift +
          (lapseShift p k) ^ 2 / lapseStiffness p k / 2 * shift ^ 2 := by
    field_simp
    ring
  have e₂ :
      shiftStiffness p k / 2 * (shift + shiftSource p k / shiftStiffness p k) ^ 2 =
        shiftStiffness p k / 2 * shift ^ 2 + shiftSource p k * shift +
          (shiftSource p k) ^ 2 / (2 * shiftStiffness p k) := by
    field_simp
    ring
  rw [e₁, e₂]
  unfold shiftGradient lapseStiffness lapseShift at shift_split
  unfold lapseStiffness lapseShift shiftSource
  linear_combination -(shift ^ 2 / 2) * shift_split

/-- With positive homogeneous expansion coefficient, the supplied scalar
velocity has a unique constrained minimum of strictly negative kinetic value. -/
theorem negative_constrained_kinetic (p : Coefficients) (k : ℝ)
    (hm : 0 < p.planckSq) (ha : 0 < p.acceleration) (hc : 0 < p.clock)
    (hD : 0 < p.expansion) (hk : 0 < k)
    (window : |(2 / 3) * p.planckSq * (p.shear - p.expansion)| * k ^ 2 < p.rods) :
    let value := kinetic p k 1 0 (-3 * p.mixing)
    ∃ lapse shift : ℝ,
      value lapse shift =
        -3 * p.planckSq * p.expansion -
          (2 * p.planckSq * p.expansion * k) ^ 2 / (2 * shiftStiffness p k) ∧
      value lapse shift < -3 * p.planckSq * p.expansion ∧
      ∀ lapse' shift' : ℝ, value lapse shift ≤ value lapse' shift' ∧
        (value lapse shift = value lapse' shift' → lapse' = lapse ∧ shift' = shift) := by
  dsimp only
  have hl := lapseStiffness_pos p k hm ha hc
  have hs := shiftStiffness_pos p k hm ha hc window
  let shift := -shiftSource p k / shiftStiffness p k
  let lapse := -lapseShift p k * shift / lapseStiffness p k
  have zero_n : lapse + lapseShift p k * shift / lapseStiffness p k = 0 := by
    dsimp [lapse]
    ring
  have zero_S : shift + shiftSource p k / shiftStiffness p k = 0 := by
    dsimp [shift]
    ring
  have value := auxiliary_squares p k lapse shift hl.ne' hs.ne'
  rw [zero_n, zero_S] at value
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at value
  refine ⟨lapse, shift, value, ?_, ?_⟩
  · rw [value]
    have source_pos : 0 < shiftSource p k := by unfold shiftSource; positivity
    have : 0 < (shiftSource p k) ^ 2 / (2 * shiftStiffness p k) := by positivity
    linarith
  · intro lapse' shift'
    let residual_n := lapse' + lapseShift p k * shift' / lapseStiffness p k
    let residual_S := shift' + shiftSource p k / shiftStiffness p k
    have trial := auxiliary_squares p k lapse' shift' hl.ne' hs.ne'
    change _ = _ + lapseStiffness p k / 2 * residual_n ^ 2 +
      shiftStiffness p k / 2 * residual_S ^ 2 at trial
    have clock_nonneg : 0 ≤ lapseStiffness p k / 2 * residual_n ^ 2 := by positivity
    have shift_nonneg : 0 ≤ shiftStiffness p k / 2 * residual_S ^ 2 := by positivity
    rw [value, trial]
    refine ⟨by linarith, ?_⟩
    intro eq
    have zero (a x : ℝ) (ha : 0 < a) (hz : a / 2 * x ^ 2 = 0) : x = 0 := by
      rcases mul_eq_zero.mp hz with h | h
      · linarith
      · exact sq_eq_zero_iff.mp h
    have both : (lapseStiffness p k / 2 * residual_n ^ 2) +
        (shiftStiffness p k / 2 * residual_S ^ 2) = 0 := by
      linear_combination -eq
    have shift_le : shiftStiffness p k / 2 * residual_S ^ 2 ≤ 0 := by
      have difference := add_le_add_right clock_nonneg (shiftStiffness p k / 2 * residual_S ^ 2)
      rwa [add_zero, add_comm _ (lapseStiffness p k / 2 * residual_n ^ 2), both] at difference
    have clock_le : lapseStiffness p k / 2 * residual_n ^ 2 ≤ 0 := by
      have difference := add_le_add_left shift_nonneg (lapseStiffness p k / 2 * residual_n ^ 2)
      rwa [zero_add, add_comm _ (lapseStiffness p k / 2 * residual_n ^ 2), both] at difference
    have shift_zero := le_antisymm shift_le shift_nonneg
    have clock_zero := le_antisymm clock_le clock_nonneg
    have hS := zero _ residual_S hs shift_zero
    have hn := zero _ residual_n hl clock_zero
    change shift' + shiftSource p k / shiftStiffness p k = 0 at hS
    change lapse' + lapseShift p k * shift' / lapseStiffness p k = 0 at hn
    have es : shift' = shift := by dsimp [shift]; linarith
    rw [es] at hn
    exact ⟨by dsimp [lapse]; linarith, es⟩

end
end D5.S3.Geometry.Lorentz.ClockExpansionScalarKinetic
