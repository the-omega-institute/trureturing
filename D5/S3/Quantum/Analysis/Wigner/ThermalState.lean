/- GID: D5/S3/Quantum/Analysis/Wigner/ThermalState
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/ThermalState
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Centered thermal Wigner profiles and positive trace-one kernel realization. -/

import D5.S3.Quantum.Analysis.Wigner.IntegralKernelGram
import D5.S3.Quantum.Analysis.Wigner.GaussianPackets
import D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import OmegaBuild.Commands

/-! # Centered thermal Wigner profiles and positive trace-one realization -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open MeasureTheory InnerProductSpace NullConeGravity HilbertSchmidt
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace

namespace D5.S3.Quantum.Analysis.Wigner

section GaussianProfile

open Set
open scoped BigOperators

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

end GaussianProfile

local notation "Position" => Lp ℂ 2 (volume : Measure ℝ)

private def envelope (s x : ℝ) : ℝ :=
  (Real.sqrt (Real.sqrt (Real.pi * s)))⁻¹ * Real.exp (-x ^ 2 / (2 * s))

/-- The feature kernel whose column Gram product is the exact centered thermal kernel. -/
def thermalFeature (s : ℝ) (ax : ℝ × ℝ) : ℂ :=
  (envelope s ax.2 * packet (Real.sqrt (s - 1 / s) * ax.2) ax.1 : ℝ)

private theorem envelope_sq (s x : ℝ) :
    envelope s x ^ 2 = (Real.sqrt (Real.pi * s))⁻¹ * Real.exp (-(1 / s) * x ^ 2) := by
  unfold envelope
  rw [mul_pow, inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _), ← Real.exp_nat_mul]
  congr 2
  ring

private theorem envelope_sq_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (fun x => envelope s x ^ 2) := by
  simp_rw [envelope_sq]
  exact (integrable_exp_neg_mul_sq (one_div_pos.mpr hs)).const_mul _

private theorem integral_envelope_sq {s : ℝ} (hs : 0 < s) :
    (∫ x, envelope s x ^ 2) = 1 := by
  simp_rw [envelope_sq]
  rw [integral_const_mul, integral_gaussian, div_div_eq_mul_div, div_one]
  exact inv_mul_cancel₀ (by positivity)

private theorem thermalFeature_sq_section (s x : ℝ) :
    (∫ a : ℝ, ‖thermalFeature s (a, x)‖ ^ 2) = envelope s x ^ 2 := by
  simp only [thermalFeature, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
  rw [integral_const_mul]
  simp only [sq, packet_overlap, sub_self, zero_mul, neg_zero, zero_div, Real.exp_zero, mul_one]

private theorem thermalFeature_sq_integrable {s : ℝ} (hs : 0 < s) :
    Integrable (fun ax => ‖thermalFeature s ax‖ ^ 2)
      ((volume : Measure ℝ).prod volume) := by
  apply (integrable_prod_iff' (by unfold thermalFeature envelope packet; fun_prop)).2
  refine ⟨Filter.Eventually.of_forall fun x => ?_, ?_⟩
  · simp only [thermalFeature, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow]
    have hp := (memLp_two_iff_integrable_sq_norm
      (memLp_packet (Real.sqrt (s - 1 / s) * x)).aestronglyMeasurable).1
        (memLp_packet (Real.sqrt (s - 1 / s) * x))
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs] at hp
    exact hp.const_mul _
  · simp only [Real.norm_of_nonneg (sq_nonneg _), thermalFeature_sq_section]
    exact envelope_sq_integrable hs

/-- The Gaussian feature is square integrable on the actual Lebesgue product space. -/
theorem memLp_thermalFeature {s : ℝ} (hs : 0 < s) :
    MemLp (thermalFeature s) 2 ((volume : Measure ℝ).prod volume) :=
  (memLp_two_iff_integrable_sq_norm (by unfold thermalFeature envelope packet; fun_prop)).2
    (thermalFeature_sq_integrable hs)

private theorem thermalFeature_sq_integral {s : ℝ} (hs : 0 < s) :
    (∫ ax, ‖thermalFeature s ax‖ ^ 2 ∂((volume : Measure ℝ).prod volume)) = 1 := by
  rw [integral_prod_symm _ (thermalFeature_sq_integrable hs)]
  simp only [thermalFeature_sq_section, integral_envelope_sq hs]

/-- The column overlap recovers the very kernel used in the Wigner transform. -/
theorem thermalFeature_gram {s : ℝ} (hs : 1 ≤ s) (xy : ℝ × ℝ) :
    (∫ a : ℝ, conj (thermalFeature s (a, xy.1)) * thermalFeature s (a, xy.2)) =
      thermalKernel s xy := by
  rcases xy with ⟨x, y⟩
  let c := Real.sqrt (s - 1 / s)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hc : c ^ 2 = s - 1 / s := by
    apply Real.sq_sqrt
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hs₀).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) (show 0 ≤ s by positivity)]
  calc
    _ = ((envelope s x * envelope s y *
        ∫ a : ℝ, packet (c * x) a * packet (c * y) a : ℝ) : ℂ) := by
      rw [← integral_const_mul, ← integral_complex_ofReal]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun a => by
        simp only [thermalFeature, Complex.conj_ofReal]
        simp only [Complex.ofReal_mul, c]
        ring
    _ = _ := by
      rw [packet_overlap]
      unfold envelope thermalKernel
      rw [Complex.ofReal_inj]
      have hp : (Real.sqrt (Real.sqrt (Real.pi * s)))⁻¹ ^ 2 =
          (Real.sqrt (Real.pi * s))⁻¹ := by
        rw [inv_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
      have he : -x ^ 2 / (2 * s) + -y ^ 2 / (2 * s) + -(c * x - c * y) ^ 2 / 4 =
          -((x + y) / 2) ^ 2 / s - s * (x - y) ^ 2 / 4 := by
        rw [← mul_sub, mul_pow, hc]
        ring
      change (_ * _ * Real.exp _) = _
      rw [← he, Real.exp_add, Real.exp_add, ← hp]
      ring

/-- The exact thermal position kernel is in L² throughout the positive-state range. -/
theorem memLp_thermalKernel {s : ℝ} (hs : 1 ≤ s) :
    MemLp (thermalKernel s) 2 ((volume : Measure ℝ).prod volume) := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hprod : Integrable (fun xy : ℝ × ℝ => envelope s xy.1 ^ 2 * envelope s xy.2 ^ 2)
      ((volume : Measure ℝ).prod volume) :=
    (envelope_sq_integrable hs₀).mul_prod (envelope_sq_integrable hs₀)
  have hpositive := mul_nonneg (sub_nonneg.mpr hs) hs₀.le
  have hdelta : 0 ≤ s - 1 / s :=
    sub_nonneg.mpr ((div_le_iff₀ hs₀).2 (by linarith))
  apply (memLp_two_iff_integrable_sq_norm (by unfold thermalKernel; fun_prop)).2
  apply hprod.mono' (by unfold thermalKernel; fun_prop)
  exact Filter.Eventually.of_forall fun ⟨x, y⟩ => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    simp only [thermalKernel, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, envelope_sq, mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat]
    have he : (2 : ℝ) * (-((x + y) / 2) ^ 2 / s - s * (x - y) ^ 2 / 4) =
        (-(1 / s) * x ^ 2 + -(1 / s) * y ^ 2) - (s - 1 / s) * (x - y) ^ 2 / 2 := by ring
    rw [he, show ∀ (u v a b : ℝ), (u * a) * (v * b) = (u * v) * (a * b) by
      intros; ring, ← Real.exp_add, ← sq]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (sub_le_self _ (by positivity))) (sq_nonneg _)

/-- One-mode position L² admits a countable complex Hilbert basis. -/
theorem position_basis :
    ∃ (w : Set Position) (b : HilbertBasis w ℂ Position), Countable w := by
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ Position
  have : IsSeparable (volume : Measure ℝ) := isSeparable_of_sigmaFinite volume
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨by norm_num⟩
  refine ⟨w, b,
    D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem.CountableBasisPort.countable_of_orthonormal
      (𝕜 := ℂ) ?_⟩
  have hOrthonormal := b.orthonormal
  rwa [hb] at hOrthonormal

/-- The normalized thermal kernel defines a positive trace-one operator on position L². -/
theorem thermal_state {s : ℝ} (hs : 1 ≤ s) :
    let ρ := integralKernelOp volume (thermalKernel s) (memLp_thermalKernel hs)
    0 ≤ ρ ∧ ∃ hρ : IsTraceClass ρ, trace ρ hρ = 1 := by
  let hF := memLp_thermalFeature (zero_lt_one.trans_le hs)
  let A := integralKernelOp volume (thermalFeature s) hF
  have hEq : integralKernelOp volume (thermalKernel s) (memLp_thermalKernel hs) =
      star A * A := by
    have hG := thermalFeature_gram hs
    have hmem : MemLp (fun xy => ∫ a : ℝ,
        conj (thermalFeature s (a, xy.1)) * thermalFeature s (a, xy.2)) 2
        ((volume : Measure ℝ).prod volume) :=
      (memLp_thermalKernel hs).ae_eq (.of_forall fun xy => (hG xy).symm)
    exact (integralKernelOp_congr_ae volume _ hmem (.of_forall fun xy => (hG xy).symm)).trans
      (integralKernelOp_gram volume _ hF hmem)
  dsimp only
  rw [hEq]
  refine ⟨star_mul_self_nonneg A,
    isTraceClass_star_mul_self_of_isHilbertSchmidt (integralKernelOp_hilbertSchmidt volume _ hF),
    ?_⟩
  obtain ⟨w, b, hw⟩ := position_basis
  have : Countable w := hw
  simpa only [thermalFeature_sq_integral (zero_lt_one.trans_le hs), Complex.ofReal_one] using
    integralKernelOp_trace_star_mul volume b (thermalFeature s) hF

end D5.S3.Quantum.Analysis.Wigner
