/- GID: D5/S3/Geometry/Lorentz/TransverseSchurSlope
   generality: G
   mirror-B: D5/B/S3/Geometry/Lorentz/TransverseSchurSlope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A two-source weighted variance gives a sharp lower bound on the Schur slope. -/

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The derivative of a transverse Schur inverse -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Lorentz.TransverseSchurSlope

noncomputable section

/-- The scalar inverse after eliminating the second variable. -/
def schur (a b d : ℝ → ℝ) (x : ℝ) : ℝ :=
  a x - b x ^ 2 / d x

/-- The derivative quadratic form on the constrained vector with first coordinate one. -/
def slope (b d : ℝ → ℝ) (a₁ b₁ d₁ x : ℝ) : ℝ :=
  a₁ - 2 * b₁ * (b x / d x) + d₁ * (b x / d x) ^ 2

/-- The constant term of the two-source quadratic form after minimizing its shift. -/
def variance (w₁ w₂ α₁ α₂ : ℝ) : ℝ :=
  w₁ * w₂ * (α₁ - α₂) ^ 2 / (w₁ + w₂)

private theorem weighted_square (w₁ w₂ α₁ α₂ τ : ℝ) (h : w₁ + w₂ ≠ 0) :
    w₁ * (α₁ - τ) ^ 2 + w₂ * (α₂ - τ) ^ 2 =
      variance w₁ w₂ α₁ α₂ +
        (w₁ + w₂) * (τ - (w₁ * α₁ + w₂ * α₂) / (w₁ + w₂)) ^ 2 := by
  unfold variance
  field_simp
  ring

/-- A lower bound on the derivative quadratic form gives a sharp static-mixing-independent
bound on the Schur derivative, even if the auxiliary entry of the inverse is negative. -/
theorem sharp_schur_slope (a b d : ℝ → ℝ) (a₁ b₁ d₁ x scale w₁ w₂ α₁ α₂ : ℝ)
    (ha : HasDerivAt a a₁ x) (hb : HasDerivAt b b₁ x) (hd : HasDerivAt d d₁ x)
    (hden : d x ≠ 0) (hscale : 0 < scale) (hw₁ : 0 < w₁) (hw₂ : 0 < w₂)
    (hsep : α₁ ≠ α₂)
    (bound : ∀ τ : ℝ,
      scale * (w₁ * (α₁ - τ) ^ 2 + w₂ * (α₂ - τ) ^ 2) ≤
        a₁ + 2 * b₁ * τ + d₁ * τ ^ 2) :
    HasDerivAt (schur a b d) (slope b d a₁ b₁ d₁ x) x ∧
      0 < scale * variance w₁ w₂ α₁ α₂ ∧
      scale * variance w₁ w₂ α₁ α₂ ≤ slope b d a₁ b₁ d₁ x := by
  have hweight := add_pos hw₁ hw₂
  have hvar : 0 < variance w₁ w₂ α₁ α₂ := by
    unfold variance
    exact div_pos (mul_pos (mul_pos hw₁ hw₂) (sq_pos_of_ne_zero (sub_ne_zero.mpr hsep))) hweight
  have hderiv : HasDerivAt (schur a b d) (slope b d a₁ b₁ d₁ x) x := by
    have hsquared : HasDerivAt (fun y => b y ^ 2) (b₁ * b x + b x * b₁) x := by
      simpa only [pow_two] using hb.fun_mul hb
    have arithmetic := ha.fun_sub (hsquared.fun_div hd hden)
    have hformula : slope b d a₁ b₁ d₁ x =
        a₁ - ((b₁ * b x + b x * b₁) * d x - b x ^ 2 * d₁) / d x ^ 2 := by
      unfold slope
      field_simp [hden]
      ring
    rw [hformula]
    exact arithmetic
  refine ⟨hderiv, mul_pos hscale hvar, ?_⟩
  have exposed := bound (-(b x / d x))
  rw [weighted_square w₁ w₂ α₁ α₂ _ hweight.ne'] at exposed
  unfold slope
  have hnonneg : 0 ≤
      scale * ((w₁ + w₂) *
        (-(b x / d x) - (w₁ * α₁ + w₂ * α₂) / (w₁ + w₂)) ^ 2) := by
    positivity
  nlinarith only [exposed, hnonneg]

end
end D5.S3.Geometry.Lorentz.TransverseSchurSlope
