import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-- Two bounds on a numerator combine sharply at their crossing.
The variables `r` and `n` denote the squared radius and squared numerator. -/
theorem pellLastPinchEnvelope {r s n : ℝ}
    (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (hs₀ : 0 < s) (hs₁ : s ≤ 2)
    (hlin : n ≤ 2 * r) (hcap : n ≤ s) :
    n * (2 + s)^2 ≤ 4 * s * (1 + r)^2 := by
  by_cases h : 2 * r ≤ s
  · have hp : 0 ≤ 2 - s * r := by
      have hb := mul_le_mul_of_nonneg_left hr₁ hs₀.le
      nlinarith
    have hdiff : 0 ≤ (s - 2 * r) * (2 - s * r) :=
      mul_nonneg (sub_nonneg.mpr h) hp
    have hfactor : 2 * s * (1 + r)^2 - r * (2 + s)^2 =
        (s - 2 * r) * (2 - s * r) := by ring
    have hmul := mul_le_mul_of_nonneg_right hlin (sq_nonneg (2 + s))
    nlinarith only [hfactor, hdiff, hmul]
  · have hdiff : 2 + s ≤ 2 * (1 + r) := by linarith
    have hsq : (2 + s)^2 ≤ (2 * (1 + r))^2 := by
      have hp := mul_nonneg (sub_nonneg.mpr hdiff)
        (show 0 ≤ 2 * (1 + r) + (2 + s) by linarith only [hr₀, hs₀])
      nlinarith only [hp]
    have hmul := mul_le_mul_of_nonneg_right hcap (sq_nonneg (2 + s))
    have hscale := mul_le_mul_of_nonneg_left hsq hs₀.le
    nlinarith only [hmul, hscale]
