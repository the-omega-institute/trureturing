/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/ZeroTests/RestrictedZeroTest
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/ZeroTests/RestrictedZeroTest
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A real compactly supported zero-occurrence identity from the integrated explicit formula. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.RHPrimeWindowMean
import D5.S3.Zeros.GRH
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

set_option autoImplicit false

noncomputable section

open MeasureTheory Set
open D5.S3.Arith.Robin.CompleteMertensPeak (U)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (actualZero)
open D5.S3.Weil.Mertens.IntegratedExplicit

namespace D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest

/-- The shifted second derivative occurring after critical-line normalization. -/
private def shiftedSecond (φ : ℝ → ℝ) (u : ℝ) : ℝ :=
  deriv (deriv φ) u - φ u / 4

private lemma continuous_shiftedSecond {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Continuous (shiftedSecond φ) :=
  ((ContDiff.deriv' (n := 0) (ContDiff.deriv' (n := 1) hφ)).continuous).sub (hφ.continuous.div_const 4)

/-- Transfer of the shifted second derivative with both boundary traces zero. -/
private lemma pair_shiftedSecond {a b : ℝ} {φ f f' f'' : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hfa : φ a = 0) (hfb : φ b = 0)
    (hf'a : deriv φ a = 0) (hf'b : deriv φ b = 0)
    (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf' : ∀ x, HasDerivAt f' (f'' x) x)
    (hf'' : Continuous f'') :
    (∫ u in a..b, f u * shiftedSecond φ u) =
      ∫ u in a..b, (f'' u - f u / 4) * φ u := by
  have cφ₁ : Continuous (deriv φ) := (ContDiff.deriv' (n := 1) hφ).continuous
  have cφ₂ : Continuous (deriv (deriv φ)) := (ContDiff.deriv' (n := 0) (ContDiff.deriv' (n := 1) hφ)).continuous
  have cf : Continuous f := continuous_iff_continuousAt.mpr fun u => (hf u).continuousAt
  have cf' : Continuous f' := continuous_iff_continuousAt.mpr fun u => (hf' u).continuousAt
  have hdφ (x : ℝ) : HasDerivAt φ (deriv φ x) x :=
    (hφ.differentiable (by norm_num) x).hasDerivAt
  have hdφ' (x : ℝ) : HasDerivAt (deriv φ) (deriv (deriv φ) x) x :=
    ((ContDiff.deriv' (n := 1) hφ).differentiable (by norm_num) x).hasDerivAt
  have h₁ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    cf.continuousOn cφ₁.continuousOn (fun x _ => hf x) (fun x _ => hdφ' x)
    (cf'.intervalIntegrable a b) (cφ₂.intervalIntegrable a b)
  have h₂ := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    cf'.continuousOn hφ.continuous.continuousOn (fun x _ => hf' x) (fun x _ => hdφ x)
    (hf''.intervalIntegrable a b) (cφ₁.intervalIntegrable a b)
  simp only [hf'a, hf'b, mul_zero, sub_self, zero_sub] at h₁
  simp only [hfa, hfb, mul_zero, sub_self, zero_sub] at h₂
  have left : (fun u => f u * shiftedSecond φ u) =
      fun u => f u * deriv (deriv φ) u - (f u / 4) * φ u := by
    funext u
    unfold shiftedSecond
    ring
  have right : (fun u => (f'' u - f u / 4) * φ u) =
      fun u => f'' u * φ u - (f u / 4) * φ u := by
    funext u
    exact sub_mul _ _ _
  have i₁ : IntervalIntegrable (fun u => f u * deriv (deriv φ) u) volume a b :=
    (cf.mul cφ₂).intervalIntegrable a b
  have i₂ : IntervalIntegrable (fun u => f'' u * φ u) volume a b :=
    (hf''.mul hφ.continuous).intervalIntegrable a b
  have ic : IntervalIntegrable (fun u => (f u / 4) * φ u) volume a b :=
    ((cf.div_const 4).mul hφ.continuous).intervalIntegrable a b
  rw [left, right, intervalIntegral.integral_sub i₁ ic, intervalIntegral.integral_sub i₂ ic,
    h₁, h₂, neg_neg]

private lemma pair_exponential {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hfa : φ a = 0) (hfb : φ b = 0)
    (hf'a : deriv φ a = 0) (hf'b : deriv φ b = 0) (c : ℝ) :
    (∫ u in a..b, Real.exp (c * u) * shiftedSecond φ u) =
      (c ^ 2 - 1 / 4) * ∫ u in a..b, Real.exp (c * u) * φ u := by
  have hd (x : ℝ) : HasDerivAt (fun u : ℝ => Real.exp (c * u))
      (c * Real.exp (c * x)) x := by
    convert ((hasDerivAt_id x).const_mul c).exp using 1 <;> simp [mul_comm]
  calc
    _ = ∫ u in a..b, (c * (c * Real.exp (c * u)) - Real.exp (c * u) / 4) * φ u :=
      pair_shiftedSecond hφ hfa hfb hf'a hf'b hd (fun x => (hd x).const_mul c) (by fun_prop)
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      ring

private lemma pair_cosine {a b : ℝ} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hfa : φ a = 0) (hfb : φ b = 0)
    (hf'a : deriv φ a = 0) (hf'b : deriv φ b = 0) (c : ℝ) :
    (∫ u in a..b, Real.cos (c * u) * shiftedSecond φ u) =
      -(1 / 4 + c ^ 2) * ∫ u in a..b, Real.cos (c * u) * φ u := by
  have hd (x : ℝ) : HasDerivAt (fun u : ℝ => Real.cos (c * u))
      (-c * Real.sin (c * x)) x := by
    convert ((hasDerivAt_id x).const_mul c).cos using 1 <;> simp [mul_comm]
  have hd' (x : ℝ) : HasDerivAt (fun u : ℝ => -c * Real.sin (c * u))
      (-c * (Real.cos (c * x) * c)) x := by
    simpa only [id, mul_one] using (((hasDerivAt_id x).const_mul c).sin).const_mul (-c)
  calc
    _ = ∫ u in a..b, (-c * (Real.cos (c * u) * c) - Real.cos (c * u) / 4) * φ u :=
      pair_shiftedSecond hφ hfa hfb hf'a hf'b hd hd' (by fun_prop)
    _ = _ := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro u _
      ring

private def decay (n : ℕ) (u : ℝ) : ℝ :=
  Real.exp (-(2 * ((n : ℝ) + 1) + 1 / 2) * u)

/-- The positive-half-line kernel of the trivial zeros after shifting and differentiating. -/
def archimedeanKernel (u : ℝ) : ℝ :=
  Real.exp (-u / 2) / (Real.exp (2 * u) - 1)

private lemma decay_hasSum {u : ℝ} (hu : 0 < u) :
    HasSum (fun n : ℕ => decay n u) (archimedeanKernel u) := by
  let q := Real.exp (-(2 * u))
  have hq : ‖q‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    linarith
  have hE : 1 < Real.exp (2 * u) := Real.one_lt_exp_iff.mpr (by linarith)
  have hterm (n : ℕ) : decay n u = (q ^ n * q) * Real.exp (-u / 2) := by
    dsimp [decay, q]
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  simp_rw [hterm]
  convert ((hasSum_geometric_of_norm_lt_one hq).mul_right q).mul_right (Real.exp (-u / 2))
    using 1
  dsimp [q, archimedeanKernel]
  rw [Real.exp_neg]
  field_simp [ne_of_gt (Real.exp_pos (2 * u)), ne_of_gt (sub_pos.mpr hE)]

private lemma archimedeanKernel_nonneg {u : ℝ} (hu : 0 < u) :
    0 ≤ archimedeanKernel u := by
  unfold archimedeanKernel
  exact div_nonneg (Real.exp_pos _).le (sub_nonneg.mpr
    (Real.one_le_exp_iff.mpr (by linarith)))

private lemma mul_archimedeanKernel_le {u : ℝ} (hu : 0 < u) :
    u * archimedeanKernel u ≤ 1 / 2 := by
  have hE : 0 < Real.exp (2 * u) - 1 := sub_pos.mpr
    (Real.one_lt_exp_iff.mpr (by linarith))
  have h1 : Real.exp (-u / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h2 := Real.add_one_le_exp (2 * u)
  rw [archimedeanKernel, ← mul_div_assoc, div_le_iff₀ hE]
  nlinarith [mul_le_mul_of_nonneg_left h1 hu.le]

/-- The differentiated trivial modes can be exchanged with the integral because
the test vanishes at the origin. The integrable majorant uses a derivative
bound for the test and the inequality (u G(u) ≤ 1/2). -/
private lemma integrate_decay_series {b : ℝ} (hb : 0 ≤ b) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hφ₀ : φ 0 = 0) :
    IntervalIntegrable (fun u => archimedeanKernel u * φ u) volume 0 b ∧
      HasSum (fun n : ℕ => ∫ u in 0..b, decay n u * φ u)
        (∫ u in 0..b, archimedeanKernel u * φ u) := by
  have hc : Continuous (deriv φ) := (ContDiff.deriv' (n := 0) hφ).continuous
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) b) hc.continuousOn
  have hM₀ : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, hb⟩)
  have hφbound (u : ℝ) (hu : u ∈ Icc 0 b) : ‖φ u‖ ≤ M * u := by
    have h := (convex_Icc (0 : ℝ) b).norm_image_sub_le_of_norm_deriv_le
      (fun x _ => hφ.differentiable (by norm_num) x) hM ⟨le_rfl, hb⟩ hu
    simpa [hφ₀, Real.norm_eq_abs, abs_of_nonneg hu.1] using h
  have hbound (u : ℝ) (hu : u ∈ Ioc 0 b) :
      ‖archimedeanKernel u * φ u‖ ≤ M / 2 := by
    have hp := archimedeanKernel_nonneg hu.1
    rw [norm_mul, Real.norm_eq_abs (archimedeanKernel u), abs_of_nonneg hp]
    calc
      _ ≤ archimedeanKernel u * (M * u) :=
        mul_le_mul_of_nonneg_left (hφbound u ⟨hu.1.le, hu.2⟩) hp
      _ = M * (u * archimedeanKernel u) := by ring
      _ ≤ M / 2 := by
        simpa only [mul_one_div] using
          mul_le_mul_of_nonneg_left (mul_archimedeanKernel_le hu.1) hM₀
  have hint : IntervalIntegrable (fun u => archimedeanKernel u * φ u) volume 0 b := by
    apply (intervalIntegrable_const (c := M / 2)).mono_fun'
    · exact (show Measurable (fun u => archimedeanKernel u * φ u) by
        have hm := hφ.continuous.measurable
        unfold archimedeanKernel
        fun_prop).aestronglyMeasurable
    · rw [uIoc_of_le hb]
      exact (ae_restrict_mem measurableSet_Ioc).mono hbound
  refine ⟨hint, ?_⟩
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n u => if 0 < u then decay n u * ‖φ u‖ else 0)
  · intro n
    exact (show Continuous (fun u => decay n u * φ u) from
      (by unfold decay; fun_prop : Continuous (decay n)).mul hφ.continuous).aestronglyMeasurable
  · intro n
    rw [uIoc_of_le hb]
    exact ae_of_all _ fun u hu => by
      rw [ite_eq_left hu.1, norm_mul, Real.norm_eq_abs (decay n u),
        abs_of_nonneg (show 0 ≤ decay n u from (Real.exp_pos _).le)]
  · rw [uIoc_of_le hb]
    exact ae_of_all _ fun u hu => by
      simp only [ite_eq_left hu.1]
      exact ((decay_hasSum hu.1).mul_right ‖φ u‖).summable
  · rw [intervalIntegrable_iff, uIoc_of_le hb]
    have heq : (fun u => ∑' n : ℕ, if 0 < u then decay n u * ‖φ u‖ else 0)
        =ᵐ[volume.restrict (Ioc 0 b)] fun u => ‖archimedeanKernel u * φ u‖ := by
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioc (a := (0 : ℝ)) (b := b))]
        with u hu
      simp only [ite_eq_left hu.1]
      rw [((decay_hasSum hu.1).mul_right ‖φ u‖).tsum_eq, norm_mul,
        Real.norm_eq_abs (archimedeanKernel u), abs_of_nonneg (archimedeanKernel_nonneg hu.1)]
    have hn := intervalIntegrable_iff.mp hint.norm
    rw [uIoc_of_le hb] at hn
    exact hn.congr heq.symm
  · rw [uIoc_of_le hb]
    exact ae_of_all _ fun u hu => (decay_hasSum hu.1).mul_right (φ u)

/-- A summable family of coefficients permits integration of bounded
continuous modes against a continuous test on a compact interval. -/
private lemma integrate_bounded_modes {a b : ℝ} {ψ F : ℝ → ℝ} (hψ : Continuous ψ)
    {coeff : ℕ → ℝ} (hc : Summable (fun n => ‖coeff n‖))
    {mode : ℕ → ℝ → ℝ} (hm : ∀ n, Continuous (mode n))
    (hb : ∀ n u, u ∈ uIoc a b → ‖mode n u‖ ≤ 1)
    (hF : ∀ u ∈ uIoc a b, HasSum (fun n => coeff n * mode n u) (F u)) :
    HasSum (fun n : ℕ => ∫ u in a..b, coeff n * mode n u * ψ u)
      (∫ u in a..b, F u * ψ u) := by
  apply intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun n u => ‖coeff n‖ * ‖ψ u‖)
  · intro n
    exact ((continuous_const.mul (hm n)).mul hψ).aestronglyMeasurable
  · intro n
    exact ae_of_all _ fun u hu => by
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (by simpa using mul_le_mul_of_nonneg_left (hb n u hu) (norm_nonneg (coeff n)))
        (norm_nonneg (ψ u))
  · exact ae_of_all _ fun u _ => hc.mul_right ‖ψ u‖
  · simp_rw [tsum_mul_right]
    exact (continuous_const.mul hψ.norm).intervalIntegrable a b
  · exact ae_of_all _ fun u hu => (hF u hu).mul_right (ψ u)

/-- The elementary part of the integrated formula pairs to the negative pole
mode. The decaying exponential is in the kernel of the shifted derivative. -/
private lemma pair_elementary {b : ℝ} {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (h₀ : φ 0 = 0) (hb : φ b = 0) (h₀' : deriv φ 0 = 0) (hb' : deriv φ b = 0)
    (c L : ℝ) :
    (∫ u in 0..b, (Real.exp (u / 2) * (c - u) - L * Real.exp (-u / 2)) *
      shiftedSecond φ u) =
      -(∫ u in 0..b, Real.exp (u / 2) * φ u) := by
  have he (u : ℝ) : HasDerivAt (fun v : ℝ => Real.exp (v / 2))
      (Real.exp (u / 2) / 2) u := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id u).div_const 2).exp
  have hn (u : ℝ) : HasDerivAt (fun v : ℝ => Real.exp (-v / 2))
      (-(Real.exp (-u / 2) / 2)) u := by
    have hd : HasDerivAt (fun v : ℝ => -v / 2) (-1 / 2) u :=
      ((hasDerivAt_id u).neg).div_const 2
    convert hd.exp using 1
    ring
  have hd (u : ℝ) : HasDerivAt (fun v : ℝ => c - v) (-1) u :=
    (hasDerivAt_id u).const_sub c
  calc
    _ = ∫ u in 0..b,
        (((Real.exp (u / 2) / 2 / 2 * (c - u) +
            (Real.exp (u / 2) / 2) * (-1) - Real.exp (u / 2) / 2) -
            L * (-(-(Real.exp (-u / 2) / 2) / 2))) -
          (Real.exp (u / 2) * (c - u) - L * Real.exp (-u / 2)) / 4) * φ u := by
        apply pair_shiftedSecond hφ h₀ hb h₀' hb'
        · intro u
          exact ((he u).mul (hd u)).sub ((hn u).const_mul L)
        · intro u
          have hp := ((he u).div_const 2).mul (hd u)
          have hq := (hn u).div_const 2 |>.neg
          convert ((hp.sub (he u)).sub (hq.const_mul L)) using 1
          · funext v
            simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply]
            ring
        · fun_prop
    _ = _ := by
      rw [← intervalIntegral.integral_neg]
      apply intervalIntegral.integral_congr
      intro u _
      ring

private def ordinate (n : ℕ) : ℝ := (actualZero n).im
private def coeff (n : ℕ) : ℝ := 1 / (1 / 4 + ordinate n ^ 2)

private lemma normalized_cosine_hasSum (u : ℝ) :
    HasSum (fun n => coeff n * Real.cos (ordinate n * u))
      (RHPrimeWindowMean.normalizedZeroSeries u).re := by
  have hmode (n : ℕ) : RHPrimeWindowMean.frequency n = (ordinate n : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [RHPrimeWindowMean.frequency_real riemannHypothesis]
      simp [Complex.mul_re]
    · simp [RHPrimeWindowMean.frequency, ordinate, Complex.mul_im]
  refine (Complex.hasSum_re (RHPrimeWindowMean.normalized_hasSum u)).congr_fun fun n => ?_
  rw [hmode, RHSharpActualEnvelope.coeff_real riemannHypothesis]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.exp_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero,
    Real.exp_zero, one_mul, zero_add]
  rfl

private lemma summable_coeff_norm : Summable (fun n => ‖coeff n‖) := by
  have hc := (RHSharpActualEnvelope.coeff_norm_hasSum riemannHypothesis).summable
  simpa only [RHSharpActualEnvelope.coeff_real riemannHypothesis, Complex.norm_real, coeff,
    ordinate] using hc

private lemma mangoldtPart_eq_zero {t : ℝ} (ht : 0 ≤ t) (h₂ : t < 2) :
    mangoldtPart t = 0 := by
  have h := mangoldtPart_eq_range ht (N := 2) (by exact_mod_cast h₂)
  rw [h]
  norm_num [Finset.sum_range_succ, mangoldtRamp]

private def elementary (u : ℝ) : ℝ :=
  Real.exp (u / 2) * (1 + Real.eulerMascheroniConstant - u) -
    Real.log (2 * Real.pi) * Real.exp (-u / 2)

private lemma normalized_on_gap {u : ℝ} (hu : 0 < u) (hlog : u < Real.log 2) :
    (RHPrimeWindowMean.normalizedZeroSeries u).re =
      elementary u + Real.exp (-u / 2) * trivialT u := by
  have ht := Real.exp_pos u
  have h₂ : Real.exp u < 2 := (Real.lt_log_iff_exp_lt (by norm_num)).mp hlog
  rw [RHPrimeWindowMean.normalizedZeroSeries, actual_integrated_explicit_formula hu,
    ← Complex.ofReal_mul, Complex.ofReal_re, U_eq_complete_ramps ht.le,
    mangoldtPart_eq_zero ht.le h₂, Real.log_exp]
  have hprod : Real.exp (-u / 2) * Real.exp u = Real.exp (u / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  unfold elementary
  calc
    _ = Real.exp (-u / 2) * Real.exp u * (1 + Real.eulerMascheroniConstant - u) -
        Real.log (2 * Real.pi) * Real.exp (-u / 2) + Real.exp (-u / 2) * trivialT u := by ring
    _ = _ := by rw [hprod]

private lemma pair_occurrences {φ : ℝ → ℝ} {b : ℝ}
    (hφ : ContDiff ℝ 2 φ) (h₀ : φ 0 = 0) (hb : φ b = 0)
    (h₀' : deriv φ 0 = 0) (hb' : deriv φ b = 0) :
    HasSum (fun n : ℕ => -(∫ u in 0..b, Real.cos (ordinate n * u) * φ u))
      (∫ u in 0..b, (RHPrimeWindowMean.normalizedZeroSeries u).re * shiftedSecond φ u) := by
  have h := integrate_bounded_modes (a := 0) (b := b) (continuous_shiftedSecond hφ) summable_coeff_norm
    (mode := fun n u => Real.cos (ordinate n * u))
    (fun _ => by fun_prop)
    (fun n u _ => by simpa [Real.norm_eq_abs] using Real.abs_cos_le_one (ordinate n * u))
    (fun u _ => normalized_cosine_hasSum u)
  refine h.congr_fun fun n => ?_
  have ha : (fun u => coeff n * Real.cos (ordinate n * u) * shiftedSecond φ u) =
      fun u => coeff n * (Real.cos (ordinate n * u) * shiftedSecond φ u) :=
    funext fun u => mul_assoc _ _ _
  rw [ha, intervalIntegral.integral_const_mul, pair_cosine hφ h₀ hb h₀' hb']
  unfold coeff
  have hn : (1 / 4 + ordinate n ^ 2 : ℝ) ≠ 0 := by positivity
  field_simp

private lemma pair_trivial {φ : ℝ → ℝ} {b : ℝ} (hb₀ : 0 ≤ b)
    (hφ : ContDiff ℝ 2 φ) (h₀ : φ 0 = 0) (hb : φ b = 0)
    (h₀' : deriv φ 0 = 0) (hb' : deriv φ b = 0) :
    (∫ u in 0..b, (Real.exp (-u / 2) * trivialT u) * shiftedSecond φ u) =
      ∫ u in 0..b, archimedeanKernel u * φ u := by
  have hterm (n : ℕ) (u : ℝ) :
      decay n u = Real.exp (-u / 2) * Real.exp (-(2 * ((n : ℝ) + 1)) * u) := by
    unfold decay
    rw [← Real.exp_add]
    congr 1
    ring
  have hmode (n : ℕ) : Continuous (decay n) := by unfold decay; fun_prop
  have hs := integrate_bounded_modes (continuous_shiftedSecond hφ)
    (by simpa [Real.norm_eq_abs, abs_of_nonneg, trivialCoeff_nonneg] using
      trivialCoeff_hasSum.summable)
    (mode := decay) (coeff := trivialCoeff) (F := fun u => Real.exp (-u / 2) * trivialT u)
    hmode
    (fun n u hu => by
      rw [uIoc_of_le hb₀] at hu
      unfold decay
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hu.1.le)
    (fun u hu => by
      rw [uIoc_of_le hb₀] at hu
      refine ((trivialT_summable hu.1.le).hasSum.mul_left (Real.exp (-u / 2))).congr_fun
        fun n => ?_
      rw [hterm]
      ring)
  have hs' := (integrate_decay_series hb₀ (hφ.of_le (by norm_num)) h₀).2
  refine (hs.congr_fun fun n => ?_).unique hs'
  have ha : (fun u => trivialCoeff n * decay n u * shiftedSecond φ u) =
      fun u => trivialCoeff n * (decay n u * shiftedSecond φ u) :=
    funext fun u => mul_assoc _ _ _
  rw [ha, intervalIntegral.integral_const_mul]
  unfold decay
  rw [pair_exponential hφ h₀ hb h₀' hb']
  have hn : (2 * ((n : ℝ) + 1) * (2 * ((n : ℝ) + 1) + 1)) ≠ 0 := by positivity
  unfold trivialCoeff
  field_simp
  ring

private lemma eq_zero_off_open_gap {f : ℝ → ℝ} {b : ℝ} (hf : Continuous f)
    (hzero : ∀ u ∉ Icc (-b) b, f u = 0) (u : ℝ) (hu : u ∉ Ioo (-b) b) :
    f u = 0 := by
  have hclosed : IsClosed {x | f x = 0} := isClosed_eq hf continuous_const
  rcases le_or_gt u (-b) with hleft | hleft
  · have hray : Iio (-b) ⊆ {x | f x = 0} := fun x hx =>
      hzero x (fun hm => (not_lt_of_ge hm.1) hx)
    exact closure_minimal hray hclosed (by rw [closure_Iio]; exact hleft)
  · have hright : b ≤ u := le_of_not_gt (fun h => hu ⟨hleft, h⟩)
    have hray : Ioi b ⊆ {x | f x = 0} := fun x hx =>
      hzero x (fun hm => (not_lt_of_ge hm.2) hx)
    exact closure_minimal hray hclosed (by rw [closure_Ioi]; exact hright)

private lemma cosine_eq_twice {φ : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hc : Continuous φ) (he : Function.Even φ) (hzero : ∀ u ∉ Ioo (-b) b, φ u = 0)
    (c : ℝ) :
    (∫ u, Real.cos (c * u) * φ u) = 2 * ∫ u in 0..b, Real.cos (c * u) * φ u := by
  let f : ℝ → ℝ := fun u => Real.cos (c * u) * φ u
  change (∫ u, f u) = 2 * ∫ u in 0..b, f u
  have hf : Continuous f := (by fun_prop : Continuous (fun u : ℝ => Real.cos (c * u))).mul hc
  have hfull : (∫ u, f u) = ∫ u in -b..b, f u := by
    rw [intervalIntegral.integral_of_le (by linarith : -b ≤ b)]
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro u hu
    simp [f, hzero u (fun hm => hu ⟨hm.1, hm.2.le⟩)]
  have hreflect : (∫ u in -b..0, f u) = ∫ u in 0..b, f u := by
    have h := intervalIntegral.integral_comp_neg f (a := -b) (b := (0 : ℝ))
    have hEven (u : ℝ) : f (-u) = f u := by
      simp only [f, mul_neg, Real.cos_neg, he u]
    simpa only [hEven, neg_zero, neg_neg] using h
  rw [hfull, ← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable (-b) 0) (hf.intervalIntegrable 0 b), hreflect, two_mul]

/-- The integrated explicit formula gives the cosine transform sum for real
even twice continuously differentiable tests that vanish at zero with
topological support in the closed gap bounded by the first prime frequency.
Each index is one analytic zero occurrence. -/
theorem hasSum_cosine_of_integrated_explicit_formula :
    let kernel : ℝ → ℝ := archimedeanKernel
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ 2 φ → Function.Even φ →
      tsupport φ ⊆ Icc (-Real.log 2) (Real.log 2) →
      φ 0 = 0 →
      IntegrableOn (fun u => (Real.exp (u / 2) - kernel u) * φ u) (Ioi 0) ∧
        HasSum (fun n : ℕ => ∫ u, Real.cos ((actualZero n).im * u) * φ u)
          (2 * ∫ u in Ioi (0 : ℝ), (Real.exp (u / 2) - kernel u) * φ u) := by
  dsimp only
  intro φ hφ he hs h₀
  let b := Real.log 2
  have hb₀ : 0 ≤ b := Real.log_nonneg (by norm_num)
  have h₀' : deriv φ 0 = 0 := by
    have hEven : (fun u => φ (-u)) = φ := funext he
    have hneg : deriv φ 0 = -deriv φ 0 := by
      simpa only [hEven, neg_zero] using (deriv_comp_neg (f := φ) (x := (0 : ℝ)))
    linarith
  have hφZero := eq_zero_off_open_gap hφ.continuous
    (fun u hu => image_eq_zero_of_notMem_tsupport (fun hm => hu (hs hm)))
  have hderivZero := eq_zero_off_open_gap (ContDiff.deriv' (n := 1) hφ).continuous
    (fun u hu => deriv_of_notMem_tsupport (fun hm => hu (hs hm)))
  have hb := hφZero b (fun h => (lt_irrefl b) h.2)
  have hb' := hderivZero b (fun h => (lt_irrefl b) h.2)
  let integrand : ℝ → ℝ := fun u => (Real.exp (u / 2) - archimedeanKernel u) * φ u
  have helem : Continuous elementary := by unfold elementary; fun_prop
  have ht : IntervalIntegrable (fun u => (Real.exp (-u / 2) * trivialT u) *
      shiftedSecond φ u) volume 0 b := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb₀]
    have ht := trivialT_continuousOn.mono (show Icc 0 b ⊆ Ici 0 from fun _ hu => hu.1)
    exact (((by fun_prop : Continuous (fun u : ℝ => Real.exp (-u / 2))).continuousOn.mul ht).mul
      (continuous_shiftedSecond hφ).continuousOn)
  have hfpa : IntervalIntegrable (fun u => Real.exp (u / 2) * φ u) volume 0 b :=
    ((by fun_prop : Continuous (fun u : ℝ => Real.exp (u / 2))).mul hφ.continuous).intervalIntegrable _ _
  have hfpg := (integrate_decay_series hb₀ (hφ.of_le (by norm_num)) h₀).1
  have hI : IntervalIntegrable integrand volume 0 b := by
    simpa only [integrand, sub_mul] using hfpa.sub hfpg
  have hout (u : ℝ) (hu : u ∈ Ioi (0 : ℝ) \ Ioc 0 b) : integrand u = 0 := by
    have hφu : φ u = 0 := image_eq_zero_of_notMem_tsupport (fun hm =>
      hu.2 ⟨hu.1, (hs hm).2⟩)
    simp [integrand, hφu]
  refine ⟨?_, ?_⟩
  · exact hI.1.of_forall_sdiff_eq_zero measurableSet_Ioi hout
  have hset : (∫ u in Ioi (0 : ℝ), integrand u) = ∫ u in 0..b, integrand u := by
    rw [intervalIntegral.integral_of_le hb₀]
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      (fun _ hu => hu.1) hout
  have hp :
      (∫ u in 0..b, (RHPrimeWindowMean.normalizedZeroSeries u).re * shiftedSecond φ u) =
      -(∫ u in 0..b, integrand u) := by
    calc
      _ = ∫ u in 0..b, elementary u * shiftedSecond φ u +
          (Real.exp (-u / 2) * trivialT u) * shiftedSecond φ u := by
        apply intervalIntegral.integral_congr_Ioo_of_le hb₀
        intro u hu
        dsimp only
        rw [normalized_on_gap hu.1 hu.2, add_mul]
      _ = _ := by
        have hi : IntervalIntegrable (fun u => elementary u * shiftedSecond φ u)
            volume 0 b := (helem.mul (continuous_shiftedSecond hφ)).intervalIntegrable 0 b
        have hsplit := intervalIntegral.integral_add hi ht
        change (∫ u in 0..b, elementary u * shiftedSecond φ u +
          (Real.exp (-u / 2) * trivialT u) * shiftedSecond φ u) = _ at hsplit
        rw [hsplit]
        rw [show (∫ u in 0..b, elementary u * shiftedSecond φ u) =
          -(∫ u in 0..b, Real.exp (u / 2) * φ u) from pair_elementary hφ h₀ hb h₀' hb' _ _,
          pair_trivial hb₀ hφ h₀ hb h₀' hb']
        simp only [integrand, sub_mul]
        rw [intervalIntegral.integral_sub hfpa hfpg]
        ring
  have ho := (pair_occurrences hφ h₀ hb h₀' hb').neg.mul_left (2 : ℝ)
  rw [hp, neg_neg, ← hset] at ho
  refine ho.congr_fun fun n => ?_
  change (∫ u, Real.cos (ordinate n * u) * φ u) = _
  simpa only [neg_neg] using cosine_eq_twice hb₀ hφ.continuous he hφZero (ordinate n)

end D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest
