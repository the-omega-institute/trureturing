import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! The signed smoothing kernel preserves a power envelope on every closed
subsector of the right half-plane. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex Filter MeasureTheory Set

namespace D5.S3.Weil.Mertens.IntegratedExplicit.MangoldtSectorEnvelopeDraft

def smoothing (U : ℝ → ℝ) (z : ℂ) : ℂ :=
  z⁻¹ * ∫ t in Ioi (0 : ℝ), (z⁻¹ * t - 2) * Complex.exp (-(z⁻¹ * t)) * (U t : ℂ)

private theorem rpow_exp_integrable {p δ : ℝ} (hp : -1 < p) (hδ : 0 < δ) :
    IntegrableOn (fun v : ℝ => v ^ p * Real.exp (-δ * v)) (Ioi 0) := by
  simpa only [Real.rpow_one] using
    integrableOn_rpow_mul_exp_neg_mul_rpow hp zero_lt_one hδ

def majorant (θ δ v : ℝ) : ℝ :=
  (v + 2) * Real.exp (-δ * v) * (1 + v ^ θ)

private theorem majorant_integrable {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 < δ) :
    IntegrableOn (majorant θ δ) (Ioi 0) := by
  have h₁ := rpow_exp_integrable (p := 1) (by norm_num) hδ
  have h₀ := rpow_exp_integrable (p := 0) (by norm_num) hδ
  have hθ₀ := rpow_exp_integrable (p := θ) (by linarith) hδ
  have hθ₁ := rpow_exp_integrable (p := 1 + θ) (by linarith) hδ
  refine (((h₁.add (h₀.const_mul (2 : ℝ))).add hθ₁).add
    (hθ₀.const_mul (2 : ℝ))).congr_fun (fun v hv => ?_) measurableSet_Ioi
  have hv₀ : (0 : ℝ) < v := hv
  change v ^ (1 : ℝ) * Real.exp (-δ * v) + 2 * (v ^ (0 : ℝ) * Real.exp (-δ * v)) +
    v ^ (1 + θ) * Real.exp (-δ * v) + 2 * (v ^ θ * Real.exp (-δ * v)) = majorant θ δ v
  rw [Real.rpow_add hv₀, Real.rpow_one, Real.rpow_zero]
  unfold majorant
  ring

/-- Scaling the signed exponential smoothing preserves the exact exponent. -/
theorem norm_smoothing_le {U : ℝ → ℝ} {θ C δ : ℝ} (hU : Measurable U)
    (hθ : 0 ≤ θ) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hbound : ∀ t : ℝ, 0 < t → |U t| ≤ C * (1 + t ^ θ))
    {z : ℂ} (hz : 1 ≤ ‖z‖) (hsector : δ ≤ ‖z‖ * z⁻¹.re) :
    ‖smoothing U z‖ ≤
      C * ‖z‖ ^ θ * ∫ v in Ioi (0 : ℝ), majorant θ δ v := by
  let R : ℝ := ‖z‖
  let w : ℂ := (R : ℂ) * z⁻¹
  have hR : 0 < R := zero_lt_one.trans_le hz
  have hRpow : 1 ≤ R ^ θ := Real.one_le_rpow hz hθ
  have hw : ‖w‖ = 1 := by
    simp only [w, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_inv_cancel₀ hR.ne'
  have hwre : δ ≤ w.re := by
    simpa only [w, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      using hsector
  let g : ℝ → ℂ := fun v => (w * v - 2) * Complex.exp (-(w * v)) * (U (R * v) : ℂ)
  let M : ℝ → ℝ := fun v => (C * R ^ θ) * majorant θ δ v
  have hM : IntegrableOn M (Ioi 0) := (majorant_integrable hθ hδ).const_mul _
  have hgM (v : ℝ) (hv : v ∈ Ioi (0 : ℝ)) : ‖g v‖ ≤ M v := by
    have hv₀ : 0 < v := hv
    have hvpow := Real.rpow_nonneg hv₀.le θ
    have hwv : ‖w * (v : ℂ)‖ = v := by
      rw [norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hv₀, one_mul]
    have hk : ‖w * (v : ℂ) - 2‖ ≤ v + 2 := by
      calc
        _ ≤ ‖w * (v : ℂ)‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
        _ = _ := by rw [hwv]; norm_num
    have he : ‖Complex.exp (-(w * v))‖ ≤ Real.exp (-δ * v) := by
      simp only [Complex.norm_exp, Complex.neg_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
      apply Real.exp_le_exp.mpr
      rw [neg_mul]
      exact neg_le_neg (mul_le_mul_of_nonneg_right hwre hv₀.le)
    have hUv : ‖(U (R * v) : ℂ)‖ ≤ (C * R ^ θ) * (1 + v ^ θ) := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      refine (hbound _ (mul_pos hR hv₀)).trans ?_
      rw [Real.mul_rpow hR.le hv₀.le]
      calc
        _ ≤ C * (R ^ θ * (1 + v ^ θ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [hRpow]) hC
        _ = _ := by ring
    calc
      ‖g v‖ = ‖w * (v : ℂ) - 2‖ * ‖Complex.exp (-(w * v))‖ * ‖(U (R * v) : ℂ)‖ := by
        simp only [g, norm_mul]
      _ ≤ (v + 2) * Real.exp (-δ * v) * ((C * R ^ θ) * (1 + v ^ θ)) := by
        apply mul_le_mul
        · exact mul_le_mul hk he (norm_nonneg _) (by positivity)
        · exact hUv
        · exact norm_nonneg _
        · positivity
      _ = M v := by dsimp [M, majorant]; ring
  have hgMeas : Measurable g := by
    have h := Complex.continuous_ofReal.measurable.comp
      (hU.comp (show Measurable (fun v : ℝ => R * v) by fun_prop))
    exact (show Measurable (fun v : ℝ => (w * v - 2) * Complex.exp (-(w * v))) by fun_prop).mul h
  have hle : ∀ᵐ v ∂volume.restrict (Ioi (0 : ℝ)), ‖g v‖ ≤ M v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v hv
    exact hgM v hv
  have hgi : IntegrableOn g (Ioi 0) := hM.mono' hgMeas.aestronglyMeasurable hle
  let f : ℝ → ℂ := fun t => (z⁻¹ * t - 2) * Complex.exp (-(z⁻¹ * t)) * (U t : ℂ)
  have hscale : (fun v => f (R * v)) = g := by
    funext v
    have harg : z⁻¹ * ((R * v : ℝ) : ℂ) = w * v := by
      simp only [ofReal_mul, w]
      ring
    dsimp [f, g]
    rw [harg]
  have hsubst := integral_comp_mul_left_Ioi' f 0 hR
  rw [hscale, mul_zero] at hsubst
  calc
    ‖smoothing U z‖ = ‖w * ∫ v in Ioi (0 : ℝ), g v‖ := by
      unfold smoothing
      change ‖z⁻¹ * ∫ v in Ioi (0 : ℝ), f v‖ = _
      rw [← hsubst, Complex.real_smul]
      congr 1
      dsimp [w]
      ring
    _ = ‖∫ v in Ioi (0 : ℝ), g v‖ := by rw [norm_mul, hw, one_mul]
    _ ≤ ∫ v in Ioi (0 : ℝ), M v :=
      (norm_integral_le_integral_norm _).trans (integral_mono_ae hgi.norm hM hle)
    _ = _ := integral_const_mul _ _

end D5.S3.Weil.Mertens.IntegratedExplicit.MangoldtSectorEnvelopeDraft
