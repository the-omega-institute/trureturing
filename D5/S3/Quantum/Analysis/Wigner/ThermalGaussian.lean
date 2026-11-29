/- GID: D5/S3/Quantum/Analysis/Wigner/ThermalGaussian
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/ThermalGaussian
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The centered thermal Gaussian kernel and its real-quadrature transform. -/

module

public import D5.S3.Quantum.Analysis.Wigner.GaussianPackets
public import Mathlib.MeasureTheory.Integral.Gamma
import OmegaBuild.Commands
import Mathlib.Tactic

/-! # Centered thermal Gaussian in real quadratures -/

compile_only_with_mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped BigOperators

set_option autoImplicit false

namespace D5.S3.Quantum.Analysis.Wigner

/-- The centered thermal position kernel with quadrature parameter `s`. -/
def thermalKernel (s : ℝ) (xy : ℝ × ℝ) : ℂ :=
  ((Real.sqrt (Real.pi * s))⁻¹ *
    Real.exp (-((xy.1 + xy.2) / 2) ^ 2 / s - s * (xy.1 - xy.2) ^ 2 / 4) : ℝ)

/-- The Gaussian thermal Wigner profile with respect to `dq dp`. -/
def thermalProfile (s : ℝ) (z : ℝ × ℝ) : ℝ :=
  (Real.pi * s)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / s)

theorem thermalKernel_wigner {s : ℝ} (hs : 0 < s) (z : ℝ × ℝ) :
    wigner (thermalKernel s) z = (thermalProfile s z : ℂ) := by
  have he (u : ℝ) : -((z.1 - u / 2 + (z.1 + u / 2)) / 2) ^ 2 / s -
      s * (z.1 - u / 2 - (z.1 + u / 2)) ^ 2 / 4 =
        -z.1 ^ 2 / s + -(s / 4) * u ^ 2 := by ring
  have H : 0 < s / 4 := by positivity
  have h (u : ℝ) :
      Complex.exp (Complex.I * (z.2 : ℂ) * u) * thermalKernel s (z.1 - u / 2, z.1 + u / 2) =
        (((Real.sqrt (Real.pi * s))⁻¹ * Real.exp (-z.1 ^ 2 / s) : ℝ) : ℂ) *
          (Complex.exp (Complex.I * (z.2 : ℂ) * u) * (Real.exp (-(s / 4) * u ^ 2) : ℂ)) := by
    unfold thermalKernel
    simp only [he, Real.exp_add, Complex.ofReal_mul]
    ring
  unfold wigner
  simp_rw [h]
  rw [integral_const_mul, gaussian_fourier H z.2]
  have hsq : Real.sqrt (Real.pi / (s / 4)) = 2 * Real.pi / Real.sqrt (Real.pi * s) := by
    apply (Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).2
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp
    ring
  rw [hsq, show 4 * (s / 4) = s by ring]
  have hc : ((2 * Real.pi)⁻¹ *
      (((Real.sqrt (Real.pi * s))⁻¹ * Real.exp (-z.1 ^ 2 / s)) *
        (2 * Real.pi / Real.sqrt (Real.pi * s) * Real.exp (-z.2 ^ 2 / s))) : ℝ) =
      thermalProfile s z := by
    unfold thermalProfile
    rw [show -(z.1 ^ 2 + z.2 ^ 2) / s = -z.1 ^ 2 / s + -z.2 ^ 2 / s by ring,
      Real.exp_add]
    have hsqrt : Real.sqrt (Real.pi * s) ≠ 0 := by positivity
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    exact (Real.sq_sqrt (by positivity)).symm
  exact_mod_cast hc

private theorem integral_gauss_prod (b : ℝ) (hb : 0 < b) :
    (∫ z : ℝ × ℝ, Real.exp (-b * (z.1 ^ 2 + z.2 ^ 2))) = Real.pi / b := by
  simp_rw [mul_add, Real.exp_add]
  rw [Measure.volume_eq_prod ℝ ℝ,
    integral_prod_mul (fun x : ℝ => Real.exp (-b * x ^ 2))
      (fun x : ℝ => Real.exp (-b * x ^ 2)), integral_gaussian, ← sq, Real.sq_sqrt (by positivity)]

theorem thermalProfile_integrals {s : ℝ} (hs : 0 < s) :
    (∫ z, ‖thermalProfile s z‖) = 1 ∧ (∫ z, (thermalProfile s z) ^ 2) = 1 / (2 * Real.pi * s) := by
  have C : Real.pi * s ≠ 0 := by positivity
  constructor
  · have h (z : ℝ × ℝ) : ‖thermalProfile s z‖ = thermalProfile s z := by
      rw [Real.norm_eq_abs, abs_of_pos]
      unfold thermalProfile
      positivity
    simp_rw [h, thermalProfile]
    rw [integral_const_mul]
    simp_rw [show ∀ x y : ℝ, -(x ^ 2 + y ^ 2) / s = -(1 / s) * (x ^ 2 + y ^ 2) by
      intro x y; ring]
    rw [integral_gauss_prod _ (by positivity)]
    field_simp
  · have h (x : ℝ) : Real.exp x ^ 2 = Real.exp (2 * x) := by
      simpa using (Real.exp_nat_mul x 2).symm
    simp_rw [thermalProfile, mul_pow, h]
    rw [integral_const_mul]
    simp_rw [show ∀ x y : ℝ, (2 : ℝ) * (-(x ^ 2 + y ^ 2) / s) =
      -(2 / s) * (x ^ 2 + y ^ 2) by intro x y; ring]
    rw [integral_gauss_prod _ (by positivity)]
    field_simp

private theorem integral_sq_gauss {b : ℝ} (hb : 0 < b) :
    (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) = Real.sqrt (Real.pi / b) / (2 * b) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := 2)
    (by norm_num) (by norm_num) hb
  simp only [Real.rpow_two] at h
  have hGamma : Real.Gamma ((2 + 1) / 2) = Real.sqrt Real.pi / 2 := by
    rw [show (2 + 1 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    ring
  have hpow : b ^ (-(2 + 1) / 2 : ℝ) = (b * Real.sqrt b)⁻¹ := by
    rw [show (-(2 + 1) / 2 : ℝ) = -(1 + 1 / 2) by norm_num, Real.rpow_neg hb.le,
      Real.rpow_add hb, Real.rpow_one, ← Real.sqrt_eq_rpow]
  rw [hGamma, hpow] at h
  have he := integral_comp_abs (f := fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2))
  simp only [sq_abs] at he
  rw [he, h, Real.sqrt_div Real.pi_pos.le]
  ring

private theorem thermalProfile_fderiv (s : ℝ) (z v : ℝ × ℝ) :
    fderiv ℝ (thermalProfile s) z v = -(2 / s) * (z.1 * v.1 + z.2 * v.2) *
      thermalProfile s z := by
  have hq := (hasFDerivAt_fst (𝕜 := ℝ) (p := z)).mul
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))
  have hp := (hasFDerivAt_snd (𝕜 := ℝ) (p := z)).mul
    (hasFDerivAt_snd (𝕜 := ℝ) (p := z))
  have h := (((hq.add hp).neg.const_mul s⁻¹).exp).const_mul ((Real.pi * s)⁻¹)
  have he : thermalProfile s = fun x : ℝ × ℝ =>
      (Real.pi * s)⁻¹ * Real.exp
        (s⁻¹ * (-(Prod.fst * Prod.fst + Prod.snd * Prod.snd) : ℝ × ℝ → ℝ) x) := by
    funext x
    change (Real.pi * s)⁻¹ * Real.exp (-(x.1 ^ 2 + x.2 ^ 2) / s) =
      (Real.pi * s)⁻¹ * Real.exp (s⁻¹ * -(x.1 * x.1 + x.2 * x.2))
    congr 2
    ring
  rw [he, h.fderiv]
  simp only [smul_apply, ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply,
    smul_eq_mul]
  change _ * (_ * (s⁻¹ * -(z.1 * v.1 + z.1 * v.1 + (z.2 * v.2 + z.2 * v.2)))) = _
  ring

/-- The coordinate directions of the real quadrature plane. -/
def quadratureDirections : Fin 2 → ℝ × ℝ := ![(1, 0), (0, 1)]

theorem thermalProfile_gradient_integral {s : ℝ} (hs : 0 < s) :
    (∑ j, ∫ z, (fderiv ℝ (thermalProfile s) z (quadratureDirections j)) ^ 2) =
      1 / (Real.pi * s ^ 2) := by
  let b := 2 / s
  let C := (2 / s * (Real.pi * s)⁻¹) ^ 2
  have hb : 0 < b := by dsimp [b]; positivity
  have h (z : ℝ × ℝ) :
      (fderiv ℝ (thermalProfile s) z (quadratureDirections 0)) ^ 2 =
        C * ((z.1 ^ 2 * Real.exp (-b * z.1 ^ 2)) * Real.exp (-b * z.2 ^ 2)) ∧
      (fderiv ℝ (thermalProfile s) z (quadratureDirections 1)) ^ 2 =
        C * (Real.exp (-b * z.1 ^ 2) * (z.2 ^ 2 * Real.exp (-b * z.2 ^ 2))) := by
    have he : Real.exp (-(z.1 ^ 2 + z.2 ^ 2) / s) ^ 2 =
        Real.exp (-b * z.1 ^ 2) * Real.exp (-b * z.2 ^ 2) := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      congr 1
      dsimp [b]
      ring
    simp only [thermalProfile_fderiv, quadratureDirections, thermalProfile, mul_pow, he]
    constructor <;> dsimp [C] <;> ring
  rw [Fin.sum_univ_two]
  simp_rw [(h _).1, (h _).2]
  rw [integral_const_mul, integral_const_mul, Measure.volume_eq_prod ℝ ℝ]
  rw [integral_prod_mul (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2))
    (fun p : ℝ => Real.exp (-b * p ^ 2)),
    integral_prod_mul (fun x : ℝ => Real.exp (-b * x ^ 2))
      (fun p : ℝ => p ^ 2 * Real.exp (-b * p ^ 2)),
    integral_sq_gauss hb, integral_gaussian]
  have hg : Real.sqrt (Real.pi / b) ^ 2 = Real.pi / b := Real.sq_sqrt (by positivity)
  calc
    _ = C * (Real.sqrt (Real.pi / b)) ^ 2 / b := by ring
    _ = _ := by
      rw [hg]
      dsimp [C, b]
      field_simp

end D5.S3.Quantum.Analysis.Wigner
