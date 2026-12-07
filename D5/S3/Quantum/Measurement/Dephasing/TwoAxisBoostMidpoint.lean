/- GID: D5/S3/Quantum/Measurement/Dephasing/TwoAxisBoostMidpoint
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Dephasing/TwoAxisBoostMidpoint
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two orthogonal spin boosts constrain affine midpoint slopes and eigenstate errors. -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Quantum.Measurement.Dephasing.TwoAxisBoostMidpoint

private theorem slope_of_nonneg_bias {a b e β : ℝ}
    (hβ : 3 / 4 ≤ β) (hβUpper : β < 1) (hb : 0 ≤ b) (hsmall : b ≤ 3 / 4)
    (hdefect : |a - (1 - b ^ 2) / (1 - β * b)| ≤ e) :
    1 - e ≤ a := by
  have hmul : β * b ≤ b := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hβUpper.le hb
  have hden : 0 < 1 - β * b := by linarith
  have hratio : 1 ≤ (1 - b ^ 2) / (1 - β * b) := by
    apply (le_div_iff₀ hden).2
    nlinarith only [mul_nonneg hb (sub_nonneg.mpr (hsmall.trans hβ))]
  linarith only [hratio, (abs_le.mp hdefect).1]

private theorem slope_of_small_bias {a b e β : ℝ}
    (hβ : 3 / 4 ≤ β) (hβUpper : β < 1) (hb : |b| ≤ 3 / 4)
    (hplus : |a - (1 - b ^ 2) / (1 + β * b)| ≤ e)
    (hminus : |a - (1 - b ^ 2) / (1 - β * b)| ≤ e) :
    1 - e ≤ a := by
  by_cases hb0 : 0 ≤ b
  · exact slope_of_nonneg_bias hβ hβUpper hb0 ((le_abs_self b).trans hb) hminus
  · apply slope_of_nonneg_bias hβ hβUpper (b := -b) (by linarith)
      ((neg_le_abs b).trans hb)
    simpa only [neg_sq, mul_neg, sub_neg_eq_add] using hplus

private theorem small_biases_of_slope {a bx bz e : ℝ}
    (he : e ≤ 1 / 4) (ha : 1 - e ≤ a) (hball : a ^ 2 + bx ^ 2 + bz ^ 2 ≤ 1) :
    |bx| ≤ 3 / 4 ∧ |bz| ≤ 3 / 4 := by
  have hslope : (3 / 4 : ℝ) ≤ a := by linarith
  have hsq : (3 / 4 : ℝ) ^ 2 ≤ a ^ 2 :=
    (sq_le_sq₀ (by norm_num) (by linarith)).2 hslope
  constructor
  · apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).1
    rw [sq_abs]
    nlinarith only [hsq, sq_nonneg bz, hball]
  · apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).1
    rw [sq_abs]
    nlinarith only [hsq, sq_nonneg bx, hball]

/-- Small midpoint defects on two axes force large signed slopes and small biases. -/
theorem midpoint_stability {ax az bx bz e β : ℝ}
    (hβ : 3 / 4 ≤ β) (hβUpper : β < 1) (he : e ≤ 1 / 4)
    (hxPlus : |ax - (1 - bx ^ 2) / (1 + β * bx)| ≤ e)
    (hxMinus : |ax - (1 - bx ^ 2) / (1 - β * bx)| ≤ e)
    (hzPlus : |az - (1 - bz ^ 2) / (1 + β * bz)| ≤ e)
    (hzMinus : |az - (1 - bz ^ 2) / (1 - β * bz)| ≤ e)
    (hxBound : |ax| + |bx| ≤ 1) (hzBound : |az| + |bz| ≤ 1)
    (hxBall : ax ^ 2 + bx ^ 2 + bz ^ 2 ≤ 1)
    (hzBall : az ^ 2 + bx ^ 2 + bz ^ 2 ≤ 1) :
    (1 - e ≤ ax ∧ |bx| ≤ e ∧ (1 - ax + |bx|) / 2 ≤ e) ∧
    (1 - e ≤ az ∧ |bz| ≤ e ∧ (1 - az + |bz|) / 2 ≤ e) := by
  have hsmall : |bx| ≤ 3 / 4 ∧ |bz| ≤ 3 / 4 := by
    by_cases hx : |bx| ≤ 3 / 4
    · exact small_biases_of_slope he (slope_of_small_bias hβ hβUpper hx hxPlus hxMinus) hxBall
    · have hz : |bz| ≤ 3 / 4 := by
        apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).1
        rw [sq_abs]
        have hxSq : (3 / 4 : ℝ) ^ 2 < bx ^ 2 := by
          rw [← sq_abs bx]
          exact (sq_lt_sq₀ (by norm_num) (abs_nonneg _)).2 (lt_of_not_ge hx)
        nlinarith only [hxSq, sq_nonneg ax, hxBall]
      exact small_biases_of_slope he (slope_of_small_bias hβ hβUpper hz hzPlus hzMinus) hzBall
  have hax : 1 - e ≤ ax := slope_of_small_bias hβ hβUpper hsmall.1 hxPlus hxMinus
  have haz : 1 - e ≤ az := slope_of_small_bias hβ hβUpper hsmall.2 hzPlus hzMinus
  have hbx : |bx| ≤ e := by linarith only [hxBound, hax, le_abs_self ax]
  have hbz : |bz| ≤ e := by linarith only [hzBound, haz, le_abs_self az]
  exact ⟨⟨hax, hbx, by linarith only [hax, hbx]⟩, ⟨haz, hbz, by linarith only [haz, hbz]⟩⟩

end D5.S3.Quantum.Measurement.Dephasing.TwoAxisBoostMidpoint
