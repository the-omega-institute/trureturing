/- GID: D5/S3/Analytic/Fourier/SignedCosineCovariance
   generality: I
   mirror-B: D5/B/S3/Analytic/Fourier/SignedCosineCovariance
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite variance estimate for the operator gain of the signed cosine covariance. -/

import D5.S3.Analytic.Fourier.CauchyWindowShort
import D5.S3.Analytic.Fourier.ExponentialWindowComparison
import D5.S3.Fourier.Concentration.FiniteSincCollisionMoment
import D5.S3.Quantum.Analysis.NullConeGravity.NullDiamondKernelHS
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Moments.Basic
import Mathlib.Probability.Moments.Variance

/-! The gain of a signed finite-window covariance is controlled by the centered second moment. -/

noncomputable section

open MeasureTheory Set Filter ProbabilityTheory InnerProductSpace
open scoped ComplexConjugate InnerProductSpace ProbabilityTheory

namespace D5.S3.Analytic.Fourier.SignedCosineCovariance

open ExponentialWindowComparison (windowMeasure WindowL2 window_integrable
  phase phase_norm phase_add phase_pair)
open CauchyWindowShort (ae_window integral_window window_contIntegrable coord moment)
open D5.S3.Fourier.Concentration.FiniteSincCollisionMoment (intervalMean intervalMean_mode)
open NullConeGravity (integralKernelOp integralKernelOp_ae integralKernelOp_inner
  integralKernelOp_adjoint integralKernelOp_congr_ae)

local notation "ν" => windowMeasure
local notation "K" => WindowL2

private def signedKernel (A Z : ℝ) (μ : Measure ℝ) (p : ℝ × ℝ) : ℂ :=
  ((∫ r, Real.cos ((Z + r / 2) * (A * (p.1 - p.2))) ∂μ : ℝ) : ℂ)

private theorem signedKernel_measurable (A Z : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    StronglyMeasurable (signedKernel A Z μ) := by
  apply Complex.continuous_ofReal.comp_stronglyMeasurable
  exact StronglyMeasurable.integral_prod_right
    (f := fun (p : ℝ × ℝ) (r : ℝ) => Real.cos ((Z + r / 2) * (A * (p.1 - p.2))))
    (by fun_prop : Continuous (fun q : (ℝ × ℝ) × ℝ =>
      Real.cos ((Z + q.2 / 2) * (A * (q.1.1 - q.1.2))))).stronglyMeasurable

private theorem signedKernel_bound (A Z : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (p : ℝ × ℝ) : ‖signedKernel A Z μ p‖ ≤ 1 := by
  rw [signedKernel, Complex.norm_real]
  simpa using norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun r : ℝ => Real.cos ((Z + r / 2) * (A * (p.1 - p.2)))) (C := 1)
    (Eventually.of_forall fun r => by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)

private theorem signedKernel_memLp (A Z : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MemLp (signedKernel A Z μ) 2 (Measure.prod ν ν) :=
  MemLp.of_bound (signedKernel_measurable A Z μ).aestronglyMeasurable 1
    (Eventually.of_forall (signedKernel_bound A Z μ))

/-- Equal signed weights give the average cosine kernel on the probability window. -/
def signedCovariance (A Z : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] : K →L[ℂ] K :=
  integralKernelOp ν (signedKernel A Z μ)
    (signedKernel_memLp A Z μ)

private def referenceKernel (t : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Real.cos (t * (p.1 - p.2)) : ℂ)

private theorem referenceKernel_measurable (t : ℝ) :
    StronglyMeasurable (referenceKernel t) :=
  (by unfold referenceKernel; fun_prop : Continuous (referenceKernel t)).stronglyMeasurable

private theorem referenceKernel_bound (t : ℝ) (p : ℝ × ℝ) :
    ‖referenceKernel t p‖ ≤ 1 := by
  simpa only [referenceKernel, Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one _

private theorem referenceKernel_memLp (t : ℝ) :
    MemLp (referenceKernel t) 2 (Measure.prod ν ν) :=
  MemLp.of_bound (referenceKernel_measurable t).aestronglyMeasurable 1
    (Eventually.of_forall (referenceKernel_bound t))

private def reference (t : ℝ) : K →L[ℂ] K :=
  integralKernelOp ν (referenceKernel t)
    (referenceKernel_memLp t)

private theorem cosine_remainder (b d : ℝ) :
    |Real.cos (b + d) - Real.cos b + Real.sin b * d| ≤ d ^ 2 / 2 := by
  by_cases hd : d = 0
  · simp [hd]
  have hne : b ≠ b + d := by intro he; apply hd; linarith
  obtain ⟨z, _, hz⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
    (Real.contDiff_cos.contDiffOn : ContDiffOn ℝ (1 + 1 : ℕ) Real.cos (uIcc b (b + d)))
  have hT : taylorWithinEval Real.cos 1 (uIcc b (b + d)) b (b + d) =
      Real.cos b - Real.sin b * d := by
    rw [taylorWithinEval_succ]
    simp [(Real.hasDerivAt_cos b).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_uIcc hne b left_mem_uIcc)]
    ring
  rw [hT] at hz
  have hz' : Real.cos (b + d) - Real.cos b + Real.sin b * d =
      -Real.cos z * d ^ 2 / 2 := by
    simp [iteratedDeriv_succ, Real.deriv_sin,
      show b + d - b = d by ring] at hz
    linarith only [hz]
  rw [hz', abs_div, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg d)]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (sq_nonneg d) (Real.abs_cos_le_one z))
    (by norm_num)

private theorem centered_square_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun r : ℝ => r) 2 μ) :
    Integrable (fun r => (r - ∫ s, s ∂μ) ^ 2) μ := by
  simpa [Real.norm_eq_abs, sq_abs] using (hμ.sub (memLp_const (∫ s : ℝ, s ∂μ))).integrable_sq

private theorem kernel_error (A Z : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hμ : MemLp (fun r : ℝ => r) 2 μ) (p : ℝ × ℝ) :
    ‖signedKernel A Z μ p - referenceKernel (A * (Z + (∫ r, r ∂μ) / 2)) p‖ ≤
      (A ^ 2 * Var[(fun r : ℝ => r); μ] / 8) * (p.1 - p.2) ^ 2 := by
  let m := ∫ r : ℝ, r ∂μ
  let b := (Z + m / 2) * (A * (p.1 - p.2))
  let c := A * (p.1 - p.2) / 2
  let L (r : ℝ) := Real.sin b * c * (r - m)
  have hi : Integrable (fun r : ℝ => r) μ := hμ.integrable (by norm_num)
  have hL : Integrable L μ := (hi.sub (integrable_const m)).const_mul _
  have hL0 : ∫ r, L r ∂μ = 0 := by
    rw [show (∫ r, L r ∂μ) = Real.sin b * c * (∫ r : ℝ, r - m ∂μ) from integral_const_mul _ _]
    rw [show (∫ r : ℝ, r - m ∂μ) = 0 by
      simpa [m, ProbabilityTheory.centralMoment] using
        (ProbabilityTheory.centralMoment_one (X := fun r : ℝ => r) (μ := μ)), mul_zero]
  have hcos : Integrable (fun r : ℝ => Real.cos ((Z + r / 2) * (A * (p.1 - p.2)))) μ :=
    (MemLp.of_bound (p := 1)
      (f := fun r : ℝ => Real.cos ((Z + r / 2) * (A * (p.1 - p.2))))
      (by fun_prop) 1 (Eventually.of_forall fun r => by
        rw [Real.norm_eq_abs]
        exact Real.abs_cos_le_one _)).integrable (by norm_num)
  have heq (r : ℝ) : b + c * (r - m) = (Z + r / 2) * (A * (p.1 - p.2)) := by
    dsimp [b, c]; ring
  have hrewrite :
      ‖signedKernel A Z μ p - referenceKernel (A * (Z + m / 2)) p‖ =
        ‖∫ r, Real.cos (b + c * (r - m)) - Real.cos b + L r ∂μ‖ := by
    simp_rw [heq]
    rw [integral_add (f := fun r : ℝ => Real.cos ((Z + r / 2) * (A * (p.1 - p.2))) -
      Real.cos b) (hcos.sub (integrable_const _)) hL,
      integral_sub hcos (integrable_const _), hL0, add_zero]
    unfold signedKernel referenceKernel
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    rw [integral_const, probReal_univ, one_smul]
    have hb : A * (Z + m / 2) * (p.1 - p.2) = b := by dsimp [b]; ring
    rw [hb, Real.norm_eq_abs]
  change ‖signedKernel A Z μ p - referenceKernel (A * (Z + m / 2)) p‖ ≤ _
  rw [hrewrite]
  calc
    _ ≤ ∫ r, (c ^ 2 / 2) * (r - m) ^ 2 ∂μ :=
      norm_integral_le_of_norm_le ((centered_square_integrable μ hμ).const_mul _)
        (Eventually.of_forall fun r => by
          simpa only [L, Real.norm_eq_abs, ← mul_assoc, mul_pow, mul_div_right_comm]
            using cosine_remainder b (c * (r - m)))
    _ = _ := by
      rw [integral_const_mul, ProbabilityTheory.variance_eq_integral hμ.aemeasurable]
      dsimp [c, m]; ring

private theorem polynomial_integrable (f : K) (p : ℝ → ℝ) (hp : Continuous p) :
    Integrable (fun x => p x * ‖f x‖) ν := by
  obtain ⟨B, hB⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1) |>.image hp.norm).bddAbove
  refine (window_integrable f).norm.bdd_mul (c := B) hp.aestronglyMeasurable ?_
  exact ae_window.mono fun x hx => hB ⟨x, hx, rfl⟩

private theorem quadratic_form_bound (f : K) :
    (∫ x, ∫ y, (x - y) ^ 2 * ‖f x‖ * ‖f y‖ ∂ν ∂ν) ≤
      (1 / 3 + 1 / Real.sqrt 5) * ‖f‖ ^ 2 := by
  let w (x : ℝ) := ‖f x‖
  let a := ∫ x, w x ∂ν
  let b := ∫ x, x * w x ∂ν
  let c := ∫ x, x ^ 2 * w x ∂ν
  let s := Real.sqrt 5
  have hs : 0 < s := by dsimp [s]; positivity
  have hs2 : s ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ha : Integrable w ν := (window_integrable f).norm
  have hb : Integrable (fun x => x * w x) ν := polynomial_integrable f id continuous_id
  have hc : Integrable (fun x => x ^ 2 * w x) ν :=
    polynomial_integrable f _ (by fun_prop)
  have hexpand (x : ℝ) :
      (∫ y, (x - y) ^ 2 * w x * w y ∂ν) =
        a * (x ^ 2 * w x) - (2 * b) * (x * w x) + c * w x := by
    simp_rw [show ∀ y, (x - y) ^ 2 * w x * w y =
      (x ^ 2 * w x) * w y - (2 * (x * w x)) * (y * w y) +
        w x * (y ^ 2 * w y) by intro y; ring]
    change (∫ y, (((fun y => (x ^ 2 * w x) * w y) -
      fun y => (2 * (x * w x)) * (y * w y)) y + w x * (y ^ 2 * w y)) ∂ν) = _
    rw [integral_add ((ha.const_mul _).sub (hb.const_mul _)) (hc.const_mul _)]
    simp only [Pi.sub_apply]
    rw [integral_sub (ha.const_mul _) (hb.const_mul _)]
    simp only [integral_const_mul]
    dsimp [a, b, c]; ring
  change (∫ x, ∫ y, (x - y) ^ 2 * w x * w y ∂ν ∂ν) ≤ _
  simp_rw [hexpand]
  change (∫ x, (((fun x => a * (x ^ 2 * w x)) - fun x => (2 * b) * (x * w x)) x +
    c * w x) ∂ν) ≤ _
  rw [integral_add ((hc.const_mul _).sub (hb.const_mul _)) (ha.const_mul _)]
  simp only [Pi.sub_apply]
  rw [integral_sub (hc.const_mul _) (hb.const_mul _)]
  simp only [integral_const_mul]
  change a * c - 2 * b * b + c * a ≤ _
  let g (x : ℝ) := 1 + s * x ^ 2
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hg0 (x : ℝ) : 0 ≤ g x := by dsimp [g]; positivity
  have hgLp : MemLp g 2 ν :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).2
      (window_contIntegrable (hg.norm.pow 2))
  have hpoly (n : ℕ) : Integrable (fun x : ℝ => x ^ n) ν :=
    window_contIntegrable (by fun_prop)
  have hcoord (x : ℝ) : coord 2 x = x := by unfold coord; ring
  have hsecond : (∫ x : ℝ, x ^ 2 ∂ν) = 1 / 3 := by
    simpa only [hcoord] using (show (∫ x, coord 2 x ^ 2 ∂ν) = 1 / 3 by
      rw [CauchyWindowShort.moment]; norm_num)
  have hfourth : (∫ x : ℝ, x ^ 4 ∂ν) = 1 / 5 := by
    simpa only [hcoord] using (show (∫ x, coord 2 x ^ 4 ∂ν) = 1 / 5 by
      rw [CauchyWindowShort.moment]; norm_num)
  have hgNorm : (∫ x, g x ^ 2 ∂ν) = 2 + 2 * s / 3 := by
    simp_rw [show ∀ x, g x ^ 2 = (1 + (2 * s) * x ^ 2) + 5 * x ^ 4 by
      intro x
      dsimp [g]
      linear_combination x ^ 4 * hs2]
    rw [integral_add (f := fun x : ℝ => 1 + 2 * s * x ^ 2)
      ((integrable_const _).add ((hpoly 2).const_mul _)) ((hpoly 4).const_mul _),
      integral_add (integrable_const _) ((hpoly 2).const_mul _)]
    simp [integral_const_mul, hsecond, hfourth]
    ring
  have hgw : (∫ x, g x * w x ∂ν) = a + s * c := by
    simp_rw [show ∀ x, g x * w x = w x + s * (x ^ 2 * w x) by
      intro x
      dsimp [g]
      ring]
    rw [integral_add ha (hc.const_mul _), integral_const_mul]
  have hCS := integral_mul_le_Lp_mul_Lq_of_nonneg (f := g) (g := w)
    (show (2 : ℝ).HolderConjugate 2 by norm_num [Real.holderConjugate_iff])
    (Eventually.of_forall hg0) (Eventually.of_forall fun x => norm_nonneg (f x))
    (by simpa using hgLp) (by simpa [w] using (Lp.memLp f).norm)
  simp only [Real.rpow_two] at hCS
  rw [hgw, hgNorm, ← NullConeGravity.KernelSections.lp_norm_sq_integral ν f,
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow,
    Real.sqrt_sq (norm_nonneg f)] at hCS
  have hac : 0 ≤ a + s * c := by
    apply add_nonneg (integral_nonneg fun _ => norm_nonneg _)
    exact mul_nonneg hs.le (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (norm_nonneg _))
  have hsq := pow_le_pow_left₀ hac hCS 2
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 + 2 * s / 3)] at hsq
  have ht : 2 * s * (a * c - 2 * b * b + c * a) ≤
      (2 + 2 * s / 3) * ‖f‖ ^ 2 := by
    nlinarith [sq_nonneg (a - s * c), mul_nonneg hs.le (sq_nonneg b)]
  apply (le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * s))
  calc
    _ ≤ _ := ht
    _ = _ := by dsimp [s]; field_simp; ring

private theorem quadratic_operator_bound {k : ℝ × ℝ → ℂ} (hk : MemLp k 2 (Measure.prod ν ν))
    {D : ℝ} (hD : 0 ≤ D) (hsym : ∀ x y, conj (k (x, y)) = k (y, x))
    (hquad : ∀ p, ‖k p‖ ≤ D * (p.1 - p.2) ^ 2) :
    ‖integralKernelOp ν k hk‖ ≤ D * (1 / 3 + 1 / Real.sqrt 5) := by
  let T := integralKernelOp ν k hk
  have hadj : T.adjoint = T := by
    dsimp [T]
    rw [integralKernelOp_adjoint]
    apply integralKernelOp_congr_ae
    exact Eventually.of_forall fun p => hsym p.2 p.1
  have hsymm : (T : K →ₗ[ℂ] K).IsSymmetric :=
    (ContinuousLinearMap.eq_adjoint_iff T T).mp hadj.symm
  rw [T.norm_eq_iSup_rayleighQuotient hsymm]
  apply ciSup_le
  intro f
  by_cases hf : f = 0
  · simp [hf]
    exact mul_nonneg hD (by positivity)
  have hfpos : 0 < ‖f‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hf)
  rw [ContinuousLinearMap.rayleighQuotient, abs_div, abs_of_pos hfpos,
    div_le_iff₀ hfpos, ContinuousLinearMap.reApplyInnerSelf_apply]
  change |(⟪T f, f⟫_ℂ).re| ≤ _
  have hinner : ⟪T f, f⟫_ℂ = ⟪f, T f⟫_ℂ := hsymm f f
  rw [hinner]
  refine (Complex.abs_re_le_norm _).trans ?_
  change ‖⟪f, integralKernelOp ν k hk f⟫_ℂ‖ ≤ _
  rw [integralKernelOp_inner]
  let q (p : ℝ × ℝ) := (p.1 - p.2) ^ 2 * ‖f p.1‖ * ‖f p.2‖
  have hq : Integrable q (Measure.prod ν ν) := by
    have hfNorm : Integrable (fun x => ‖f x‖) ν := (window_integrable f).norm
    have hcont : Continuous (fun p : ℝ × ℝ => (p.1 - p.2) ^ 2) := by fun_prop
    have hprod := (hfNorm.mul_prod hfNorm).bdd_mul (c := 4) hcont.aestronglyMeasurable
    simpa only [q, mul_assoc] using hprod (by
      have hf₁ : QuasiMeasurePreserving Prod.fst (Measure.prod ν ν) ν :=
        Measure.quasiMeasurePreserving_fst
      have hf₂ : QuasiMeasurePreserving Prod.snd (Measure.prod ν ν) ν :=
        Measure.quasiMeasurePreserving_snd
      filter_upwards [hf₁.ae ae_window, hf₂.ae ae_window] with p hx hy
      have hh : |p.1 - p.2| ≤ 2 :=
        abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩
      have hp : (p.1 - p.2) ^ 2 ≤ 4 :=
        ((sq_le_sq (a := p.1 - p.2) (b := 2)).mpr (by simpa using hh)).trans (by norm_num)
      simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (p.1 - p.2))] using hp)
  calc
    _ ≤ ∫ p, D * q p ∂(Measure.prod ν ν) := by
      refine norm_integral_le_of_norm_le (hq.const_mul _) (Eventually.of_forall fun p => ?_)
      simp only [norm_mul, Complex.norm_conj]
      calc
        _ ≤ (‖f p.1‖ * (D * (p.1 - p.2) ^ 2)) * ‖f p.2‖ := by gcongr; exact hquad p
        _ = _ := by dsimp [q]; ring
    _ ≤ _ := by
      rw [integral_const_mul, integral_prod q hq, mul_assoc]
      exact mul_le_mul_of_nonneg_left (quadratic_form_bound f) hD

private theorem phase_memLp (t : ℝ) : MemLp (phase t) 2 ν := by
  have hc : Continuous (phase t) := by unfold phase; fun_prop
  exact MemLp.of_bound hc.aestronglyMeasurable 1
    (Eventually.of_forall fun x => (phase_norm t x).le)

private def mode (t : ℝ) : K := (phase_memLp t).toLp (phase t)

private theorem mode_inner (t u : ℝ) :
    ⟪mode t, mode u⟫_ℂ = (Real.sinc (u - t) : ℂ) := by
  have hmean : (∫ x, phase (u - t) x ∂ν) = (Real.sinc (u - t) : ℂ) := by
    rw [integral_window]
    have h := intervalMean_mode (a := 1) (by norm_num) (-(u - t))
    simp only [one_mul, Real.sinc_neg] at h
    rw [← h]
    simp only [intervalMean, mul_one, one_div]
    congr 1
    apply intervalIntegral.integral_congr
    intro x _
    unfold phase
    congr 1
    push_cast
    ring
  have hpair : ⟪mode t, mode u⟫_ℂ = ∫ x, conj (phase t x) * mode u x ∂ν := by
    simpa only [mode, star_star, Pi.star_apply, starRingEnd_apply] using
      NullConeGravity.KernelSections.section_inner ν (phase_memLp t).star (mode u)
  rw [hpair, ← hmean]
  apply integral_congr_ae
  filter_upwards [(phase_memLp u).coeFn_toLp] with x hu
  change (mode u) x = phase u x at hu
  rw [hu]
  rw [show conj (phase t x) = phase (-t) x by
    simpa [phase, mul_neg, neg_mul] using (phase_pair t x 0).symm,
    ← phase_add, sub_eq_neg_add]

private theorem reference_eq_rankOne (t : ℝ) :
    reference t = (1 / 2 : ℂ) •
      (rankOne ℂ (mode t) (mode t) + rankOne ℂ (mode (-t)) (mode (-t))) := by
  ext f : 1
  apply Lp.ext
  have hmode (u : ℝ) :
      rankOne ℂ (mode u) (mode u) f =ᵐ[ν]
        fun x => ⟪mode u, f⟫_ℂ * phase u x := by
    rw [rankOne_apply]
    filter_upwards [Lp.coeFn_smul ⟪mode u, f⟫_ℂ (mode u),
      (phase_memLp u).coeFn_toLp] with x hx hmx
    change (mode u) x = phase u x at hmx
    simpa only [Pi.smul_apply, smul_eq_mul, hmx] using hx
  have hi (u : ℝ) :
      ⟪mode u, f⟫_ℂ = ∫ y, conj (phase u y) * f y ∂ν := by
    simpa only [mode, star_star, Pi.star_apply, starRingEnd_apply] using
      NullConeGravity.KernelSections.section_inner ν (phase_memLp u).star f
  have hI (u : ℝ) : Integrable (fun y => conj (phase u y) * f y) ν := by
    refine (window_integrable f).bdd_mul (c := 1)
      (by unfold phase; fun_prop) (Eventually.of_forall fun y => ?_)
    rw [Complex.norm_conj, phase_norm]
  rw [smul_apply, add_apply]
  filter_upwards [integralKernelOp_ae ν (referenceKernel t)
      (referenceKernel_memLp t) f,
    Lp.coeFn_smul (1 / 2 : ℂ)
      (rankOne ℂ (mode t) (mode t) f + rankOne ℂ (mode (-t)) (mode (-t)) f),
    Lp.coeFn_add (rankOne ℂ (mode t) (mode t) f) (rankOne ℂ (mode (-t)) (mode (-t)) f),
    hmode t, hmode (-t)] with x hx hs ha hp hm
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul] at hs ha
  change reference t f x = _ at hx
  rw [hx, hs, ha, hp, hm, hi, hi, ← integral_mul_const, ← integral_mul_const,
    ← integral_add ((hI t).mul_const _) ((hI (-t)).mul_const _), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  have he (u : ℝ) : phase u x * conj (phase u y) = phase u (x - y) := by
    rw [mul_comm, ← phase_pair]
    unfold phase
    congr 1
    push_cast
    ring
  have hc : phase t (x - y) + phase (-t) (x - y) =
      2 * referenceKernel t (x, y) := by
    simpa only [phase, neg_mul, neg_neg, Complex.ofReal_neg, referenceKernel,
      Complex.ofReal_cos, add_comm] using (Complex.two_cos (x := (↑(t * (x - y)) : ℂ))).symm
  calc
    _ = (1 / 2 : ℂ) * ((phase t x * conj (phase t y) +
        phase (-t) x * conj (phase (-t) y)) * f y) := by rw [he, he, hc]; ring
    _ = _ := by ring

private theorem reference_norm (t : ℝ) :
    ‖reference t‖ = (1 + |Real.sinc (2 * t)|) / 2 := by
  let p := mode t + mode (-t)
  let q := mode t - mode (-t)
  let c := Real.sinc (2 * t)
  have hpp : ⟪p, p⟫_ℂ = ((2 + 2 * c : ℝ) : ℂ) := by
    simp only [p, c, inner_add_left, inner_add_right, mode_inner, sub_self, Real.sinc_zero,
      Real.sinc_neg, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat,
      show -t - t = -(2 * t) by ring, show t - -t = 2 * t by ring]
    ring
  have hqq : ⟪q, q⟫_ℂ = ((2 - 2 * c : ℝ) : ℂ) := by
    simp only [q, c, inner_sub_left, inner_sub_right, mode_inner, sub_self, Real.sinc_zero,
      Real.sinc_neg, Complex.ofReal_one, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat,
      show -t - t = -(2 * t) by ring, show t - -t = 2 * t by ring]
    ring
  have hpq : ⟪p, q⟫_ℂ = 0 := by
    simp only [p, q, inner_add_left, inner_sub_right, mode_inner, sub_self, Real.sinc_zero,
      Real.sinc_neg, Complex.ofReal_one,
      show -t - t = -(2 * t) by ring, show t - -t = 2 * t by ring]
    ring
  let P := rankOne ℂ p p
  let Q := rankOne ℂ q q
  have href : reference t = (1 / 4 : ℂ) • (P + Q) := by
    rw [reference_eq_rankOne]
    ext f : 1
    simp only [smul_apply, add_apply, P, Q,
      rankOne_apply, p, q, inner_add_left, inner_sub_left]
    module
  have hP : IsSelfAdjoint P := by
    change ContinuousLinearMap.adjoint P = P
    simp [P]
  have hQ : IsSelfAdjoint Q := by
    change ContinuousLinearMap.adjoint Q = Q
    simp [Q]
  have hPQ : P * Q = 0 := by
    change rankOne ℂ p p ∘L rankOne ℂ q q = 0
    rw [rankOne_comp_rankOne, hpq, zero_smul]
  have hmax : ‖P + Q‖ = max ‖P‖ ‖Q‖ := IsSelfAdjoint.norm_add_eq_max (A := K →L[ℂ] K) hP hQ hPQ
  rw [href, norm_smul, hmax]
  have hp : ‖p‖ * ‖p‖ = 2 + 2 * c := by
    simpa [inner_self_eq_norm_sq_to_K, sq] using congrArg Complex.re hpp
  have hq : ‖q‖ * ‖q‖ = 2 - 2 * c := by
    simpa [inner_self_eq_norm_sq_to_K, sq] using congrArg Complex.re hqq
  simp only [P, Q, norm_rankOne, hp, hq, norm_div, norm_one, Complex.norm_ofNat]
  change (1 / 4 : ℝ) * max (2 + 2 * c) (2 - 2 * c) = (1 + |c|) / 2
  rcases le_total 0 c with hc | hc
  · rw [abs_of_nonneg hc, max_eq_left (by linarith)]
    ring
  · rw [abs_of_nonpos hc, max_eq_right (by linarith)]
    ring

/-- The error in the actual gain is bounded by the variance of the offset law. -/
theorem abs_norm_signedCovariance_sub_sinc_le {A : ℝ} (Z : ℝ)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : MemLp (fun r : ℝ => r) 2 μ) :
    |‖signedCovariance A Z μ‖ - (1 + |Real.sinc (2 * A * Z + A * (∫ r, r ∂μ))|) / 2| ≤
      ((1 / 3 + 1 / Real.sqrt 5) / 8) * A ^ 2 * Var[(fun r : ℝ => r); μ] := by
  let t := A * (Z + (∫ r, r ∂μ) / 2)
  let D := A ^ 2 * Var[(fun r : ℝ => r); μ] / 8
  let k (p : ℝ × ℝ) := signedKernel A Z μ p - referenceKernel t p
  have hSigned := signedKernel_memLp A Z μ
  have hRef := referenceKernel_memLp t
  have hk : MemLp k 2 (Measure.prod ν ν) := hSigned.sub hRef
  have hs (x y : ℝ) : conj (k (x, y)) = k (y, x) := by
    simp only [k, map_sub, signedKernel, referenceKernel, Complex.conj_ofReal]
    rw [show y - x = -(x - y) by ring]
    simp only [mul_neg, Real.cos_neg]
  have hdiff : signedCovariance A Z μ - reference t = integralKernelOp ν k hk := by
    ext f : 1
    apply Lp.ext
    rw [sub_apply]
    filter_upwards [integralKernelOp_ae ν k hk f,
      integralKernelOp_ae ν (signedKernel A Z μ) hSigned f,
      integralKernelOp_ae ν (referenceKernel t) hRef f,
      Lp.coeFn_sub (signedCovariance A Z μ f) (reference t f),
      NullConeGravity.KernelSections.kernel_section_memLp ν hSigned,
      NullConeGravity.KernelSections.kernel_section_memLp ν hRef]
      with x hx h₁ h₂ hd h₁Lp h₂Lp
    rw [hd, hx]
    simp only [Pi.sub_apply]
    change signedCovariance A Z μ f x = _ at h₁
    change reference t f x = _ at h₂
    have h₁int : Integrable (fun y => signedKernel A Z μ (x, y) * f y) ν :=
      h₁Lp.integrable_mul (Lp.memLp f)
    have h₂int : Integrable (fun y => referenceKernel t (x, y) * f y) ν :=
      h₂Lp.integrable_mul (Lp.memLp f)
    rw [h₁, h₂, ← integral_sub h₁int h₂int]
    simp [k, sub_mul]
  have hD : 0 ≤ D :=
    div_nonneg (mul_nonneg (sq_nonneg _) (variance_nonneg _ _)) (by norm_num)
  have hnorm := quadratic_operator_bound hk hD hs (kernel_error A Z μ hμ)
  have ht : 2 * A * Z + A * (∫ r, r ∂μ) = 2 * t := by
    change _ = 2 * (A * (Z + (∫ r, r ∂μ) / 2))
    ring
  rw [ht, ← reference_norm t]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [hdiff]
  refine hnorm.trans_eq ?_
  change (A ^ 2 * _ / 8) * _ = _
  ring

example (Z : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] (f : K) :
    signedCovariance 0 Z μ f =ᵐ[ν] fun _ => ∫ y, f y ∂ν := by
  filter_upwards [integralKernelOp_ae ν (signedKernel 0 Z μ)
    (signedKernel_memLp 0 Z μ) f] with x hx
  change signedCovariance 0 Z μ f x = _ at hx
  simpa [signedKernel] using hx

end D5.S3.Analytic.Fourier.SignedCosineCovariance
