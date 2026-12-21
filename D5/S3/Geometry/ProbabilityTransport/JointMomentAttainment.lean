/- GID: D5/S3/Geometry/ProbabilityTransport/JointMomentAttainment
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointMomentAttainment
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Equality requires full budget and sign-specific contact with the affine residual. -/

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Ring

/-! # Equality in the affine upper bound for two-moment losses -/

namespace CostTransport.JointMomentAttainment

open MeasureTheory

/-- An admissible density reaches the affine upper bound precisely when it spends
the whole budget and its two signs lie almost everywhere on their contact levels. -/
theorem pairing_eq_budget_mul_iff (Q : Measure ℝ) (F u : ℝ → ℝ) {a b d ρ : ℝ}
    (hd : 0 < d) (hu : Integrable u Q)
    (huw : Integrable (fun w => u w * w) Q)
    (huF : Integrable (fun w => u w * F w) Q)
    (hFit : ∀ᵐ w ∂Q, |F w - (a + b * w)| ≤ d)
    (hZero : (∫ w, u w ∂Q) = 0)
    (hTime : (∫ w, u w * w ∂Q) = 0)
    (hBudget : (∫ w, |u w| ∂Q) ≤ ρ) :
    (∫ w, u w * F w ∂Q) = ρ * d ↔
      (∫ w, |u w| ∂Q) = ρ ∧
        ∀ᵐ w ∂Q, (0 < u w → F w - (a + b * w) = d) ∧
          (u w < 0 → F w - (a + b * w) = -d) := by
  let R : ℝ → ℝ := fun w => F w - (a + b * w)
  have hPoint : (fun w => u w * R w) = fun w => u w * F w - (a * u w + b * (u w * w)) := by
    funext w
    dsimp [R]
    ring
  have hLinear := (hu.const_mul a).add (huw.const_mul b)
  have huR : Integrable (fun w => u w * R w) Q := by
    rw [hPoint]
    exact huF.sub hLinear
  have hPair : (∫ w, u w * R w ∂Q) = ∫ w, u w * F w ∂Q := by
    have hSub :
        (∫ w, u w * F w - (a * u w + b * (u w * w)) ∂Q) =
          (∫ w, u w * F w ∂Q) - ∫ w, a * u w + b * (u w * w) ∂Q := by
      simpa only [Pi.add_apply] using integral_sub huF hLinear
    rw [hPoint, hSub, integral_add (hu.const_mul a) (huw.const_mul b)]
    simp [integral_const_mul, hZero, hTime]
  have hAbs : Integrable (fun w => |u w| * d) Q := hu.abs.mul_const d
  have hCompare : (fun w => u w * R w) ≤ᵐ[Q] (fun w => |u w| * d) := by
    filter_upwards [hFit] with w hw
    calc
      _ ≤ |u w * R w| := le_abs_self _
      _ = |u w| * |R w| := abs_mul _ _
      _ ≤ |u w| * d := mul_le_mul_of_nonneg_left hw (abs_nonneg _)
  have hEquality := integral_eq_iff_of_ae_le huR hAbs hCompare
  rw [hPair, integral_mul_const] at hEquality
  have hPointEquality :
      (fun w => u w * R w) =ᵐ[Q] (fun w => |u w| * d) ↔
        ∀ᵐ w ∂Q, (0 < u w → R w = d) ∧ (u w < 0 → R w = -d) := by
    constructor
    · intro h
      filter_upwards [h] with w hw
      constructor
      · intro hpos
        rw [abs_of_pos hpos] at hw
        exact mul_left_cancel₀ hpos.ne' hw
      · intro hneg
        rw [abs_of_neg hneg, neg_mul, ← mul_neg] at hw
        exact mul_left_cancel₀ hneg.ne hw
    · intro h
      filter_upwards [h] with w hw
      rcases lt_trichotomy (u w) 0 with hneg | hzero | hpos
      · rw [hw.2 hneg, abs_of_neg hneg, mul_neg, neg_mul]
      · simp [hzero]
      · rw [hw.1 hpos, abs_of_pos hpos]
  constructor
  · intro h
    have hUpper := integral_mono_ae huR hAbs hCompare
    rw [hPair, h, integral_mul_const] at hUpper
    have hCost : (∫ w, |u w| ∂Q) = ρ :=
      le_antisymm hBudget (le_of_mul_le_mul_right hUpper hd)
    exact ⟨hCost, hPointEquality.mp (hEquality.mp (by rw [hCost, h]))⟩
  · rintro ⟨hCost, hContact⟩
    rw [← hCost]
    exact hEquality.mpr (hPointEquality.mpr hContact)

end CostTransport.JointMomentAttainment
