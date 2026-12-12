/- GID: D5/S3/Geometry/Lorentz/QuaternionBoostFactor
   generality: I
   mirror-B: D5/B/S3/Geometry/Lorentz/QuaternionBoostFactor
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered quaternion filtering, the strict polar parameter and the outgoing half velocity. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option relaxedAutoImplicit false
open scoped Quaternion

namespace D5.S3.Geometry.Lorentz.QuaternionBoostFactor

/-- The real-linear quaternion presentation of the unnormalized filter. -/
def filter (axis w q : ℍ[ℝ]) : ℍ[ℝ] :=
  q - w * q * axis

/-- Ordered filter composition factors as a left quaternion multiplier and one filter. -/
theorem ordered_factors (axis w₁ w₂ q : ℍ[ℝ]) (haxis : axis * axis = -1)
    (hc : 1 - w₁ * w₂ ≠ 0) :
    filter axis w₁ (filter axis w₂ q) =
      (1 - w₁ * w₂) * filter axis ((1 - w₁ * w₂)⁻¹ * (w₁ + w₂)) q := by
  let c := 1 - w₁ * w₂
  change filter axis w₁ (filter axis w₂ q) = c * filter axis (c⁻¹ * (w₁ + w₂)) q
  have hc' : c ≠ 0 := hc
  have hcancel : c * (c⁻¹ * (w₁ + w₂)) = w₁ + w₂ := by
    rw [← mul_assoc, mul_inv_cancel₀ hc', one_mul]
  calc
    filter axis w₁ (filter axis w₂ q) =
        q - (w₁ + w₂) * q * axis + (w₁ * w₂ * q) * (axis * axis) := by
      unfold filter
      noncomm_ring
    _ = c * q - (w₁ + w₂) * q * axis := by
      rw [haxis]
      dsimp [c]
      noncomm_ring
    _ = c * filter axis (c⁻¹ * (w₁ + w₂)) q := by
      simp only [filter, mul_sub]
      rw [← mul_assoc c (c⁻¹ * (w₁ + w₂) * q) axis,
        ← mul_assoc c (c⁻¹ * (w₁ + w₂)) q, hcancel]

/-- The two input filter deficits equal the difference of two squared quaternion norms. -/
theorem ordered_norm_balance (w₁ w₂ : ℍ[ℝ]) (h₁ : w₁.re = 0) (h₂ : w₂.re = 0) :
    Quaternion.normSq (1 - w₁ * w₂) - Quaternion.normSq (w₁ + w₂) =
      (1 - Quaternion.normSq w₁) * (1 - Quaternion.normSq w₂) := by
  rw [sub_eq_add_neg (1 : ℍ[ℝ]) (w₁ * w₂), Quaternion.normSq_add, Quaternion.normSq_add]
  simp [h₁, h₂]
  ring

/-- For strict imaginary filter inputs, the polar factor is again a strict imaginary filter. -/
theorem ordered_polar_factor (w₁ w₂ : ℍ[ℝ]) (h₁ : w₁.re = 0) (h₂ : w₂.re = 0)
    (hn₁ : Quaternion.normSq w₁ < 1) (hn₂ : Quaternion.normSq w₂ < 1) :
    let c := 1 - w₁ * w₂
    let m := c⁻¹ * (w₁ + w₂)
    c ≠ 0 ∧ m.re = 0 ∧ Quaternion.normSq m < 1 ∧
      Quaternion.normSq c * (1 - Quaternion.normSq m) =
        (1 - Quaternion.normSq w₁) * (1 - Quaternion.normSq w₂) := by
  dsimp only
  let c : ℍ[ℝ] := 1 - w₁ * w₂
  let m : ℍ[ℝ] := c⁻¹ * (w₁ + w₂)
  change c ≠ 0 ∧ m.re = 0 ∧ Quaternion.normSq m < 1 ∧ _
  have hbalance : Quaternion.normSq c - Quaternion.normSq (w₁ + w₂) =
      (1 - Quaternion.normSq w₁) * (1 - Quaternion.normSq w₂) :=
    ordered_norm_balance w₁ w₂ h₁ h₂
  have hpositive : 0 < (1 - Quaternion.normSq w₁) * (1 - Quaternion.normSq w₂) :=
    mul_pos (sub_pos.mpr hn₁) (sub_pos.mpr hn₂)
  have hc : c ≠ 0 := by
    intro hz
    rw [hz, map_zero] at hbalance
    have : 0 ≤ Quaternion.normSq (w₁ + w₂) := Quaternion.normSq_nonneg
    linarith
  have hmre : m.re = 0 := by
    have hzero : (star c * (w₁ + w₂)).re = 0 := by
      simp [c, h₁, h₂]
      ring
    change (c⁻¹ * (w₁ + w₂)).re = 0
    rw [Quaternion.inv_def, Algebra.smul_mul_assoc, Quaternion.re_smul, hzero, smul_zero]
  have hmnorm : Quaternion.normSq c * Quaternion.normSq m = Quaternion.normSq (w₁ + w₂) := by
    rw [← map_mul]
    change Quaternion.normSq (c * (c⁻¹ * (w₁ + w₂))) = Quaternion.normSq (w₁ + w₂)
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hdeficit : Quaternion.normSq c * (1 - Quaternion.normSq m) =
      (1 - Quaternion.normSq w₁) * (1 - Quaternion.normSq w₂) := by
    rw [mul_sub, mul_one, hmnorm, hbalance]
  have hmstrict : Quaternion.normSq m < 1 := by
    by_contra! hm
    have hnonpos := mul_nonpos_of_nonneg_of_nonpos (Quaternion.normSq_nonneg (a := c))
      (sub_nonpos.mpr hm)
    linarith
  exact ⟨hc, hmre, hmstrict, hdeficit⟩

/-- Rotating the polar factor changes the half velocity to the right quotient. -/
theorem outgoing_half_velocity (w₁ w₂ : ℍ[ℝ]) (hc : 1 - w₁ * w₂ ≠ 0) :
    let c := 1 - w₁ * w₂
    c * (c⁻¹ * (w₁ + w₂)) * c⁻¹ = (w₁ + w₂) * c⁻¹ := by
  dsimp only
  rw [← mul_assoc (1 - w₁ * w₂), mul_inv_cancel₀ hc, one_mul]

/-- Moving the left multiplier to the input changes the filter to the outgoing half velocity. -/
theorem ordered_outgoing_factor (axis w₁ w₂ q : ℍ[ℝ]) (haxis : axis * axis = -1)
    (hc : 1 - w₁ * w₂ ≠ 0) :
    let c := 1 - w₁ * w₂
    filter axis w₁ (filter axis w₂ q) =
      filter axis ((w₁ + w₂) * c⁻¹) (c * q) := by
  let c := 1 - w₁ * w₂
  change filter axis w₁ (filter axis w₂ q) = filter axis ((w₁ + w₂) * c⁻¹) (c * q)
  have hc' : c ≠ 0 := hc
  calc
    filter axis w₁ (filter axis w₂ q) =
        c * filter axis (c⁻¹ * (w₁ + w₂)) q := ordered_factors _ _ _ _ haxis hc
    _ = c * q - (w₁ + w₂) * q * axis := by
      unfold filter
      rw [mul_sub]
      congr 1
      calc
        c * (c⁻¹ * (w₁ + w₂) * q * axis) =
            (c * c⁻¹) * (w₁ + w₂) * q * axis := by noncomm_ring
        _ = _ := by rw [mul_inv_cancel₀ hc', one_mul]
    _ = filter axis ((w₁ + w₂) * c⁻¹) (c * q) := by
      unfold filter
      congr 1
      calc
        (w₁ + w₂) * q * axis = (w₁ + w₂) * (c⁻¹ * c) * q * axis := by
          rw [inv_mul_cancel₀ hc', mul_one]
        _ = (w₁ + w₂) * c⁻¹ * (c * q) * axis := by noncomm_ring

end D5.S3.Geometry.Lorentz.QuaternionBoostFactor
