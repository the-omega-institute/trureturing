import D5.S3.Analytic.Laplace.EulerPoleObstruction
import D5.S3.Weil.Mertens.IntegratedExplicit.CompleteMangoldtLaurent
import D5.S3.Weil.Mertens.IntegratedExplicit.PrimeOnlyTailCorrection
import D5.S3.Weil.Probability.AnalyticLogarithmicContinuation
import D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction
import Mathlib.Analysis.Complex.Convex
import Mathlib.NumberTheory.Harmonic.ZetaAsymp

/-!
The signed primitive of the actual prime-only Chebyshev tail controls the right
edge of the zero strip. In logarithmic coordinates, prime powers change the
primitive by at most a linear term. Integration by parts puts the original
Mangoldt transform in terms of the complete primitive, which has a Laplace
transform on the full open half-plane to the right of the growth exponent.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Topology
open D5.S3.Arith.Robin.CompleteMertensPeak (Q U)
open D5.S3.Weil.Mertens.CompleteChebyshevTailIdentity (complete_chebyshev_tail_identity)
open D5.S3.Weil.Mertens.WeightedPrimeLimit (chebyshev_error_kernel_integrable)
open D5.S3.Weil.Mertens.IntegratedExplicit.PrimeOnlyTailCorrection
  (primeTail prime_integrable prime_power_window_correction)
open D5.S3.Weil.Probability.AnalyticLogarithmicContinuation
  (local_logarithmic_equation_zero_free)
open D5.S3.Weil.ZetaBridge.RightHalfStripRiemannReduction
  (golden_right_half_strip_implies_rh)

namespace D5.S3.Weil.Mertens.IntegratedExplicit.DraftSignedPrimePrimitiveStrip

open D5.S3.Analytic.Laplace

private def cutoff : ℝ := Real.log 2

private lemma cutoff_nonneg : 0 ≤ cutoff := Real.log_nonneg (by norm_num)

private lemma two_le_exp_of_cutoff_le {t : ℝ} (ht : cutoff ≤ t) : 2 ≤ Real.exp t := by
  simpa only [cutoff, Real.exp_log (by norm_num : (0 : ℝ) < 2)] using
    Real.exp_le_exp.mpr ht

/-- The signed primitive of the tail of the actual Chebyshev theta count. -/
def signedPrimePrimitive (T : ℝ) : ℝ :=
  ∫ x in 2..Real.exp T, primeTail x / Real.sqrt x

/-- Eventual exponential bounds with arbitrarily small positive slack. -/
def HasExponentBound (β : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
    ∀ᶠ t in atTop, ‖f t‖ ≤ C * Real.exp ((β + ε - 1 / 2) * t)

private def completeDensity (t : ℝ) : ℝ :=
  Real.exp (-t / 2) * U (Real.exp t)

private def completePrimitive (T : ℝ) : ℝ :=
  ∫ t in cutoff..T, completeDensity t

private lemma completeDensity_continuous : Continuous completeDensity :=
  (show Continuous (fun t : ℝ => Real.exp (-t / 2)) by fun_prop).mul U_exp_continuous

private lemma completePrimitive_hasDerivAt (t : ℝ) :
    HasDerivAt completePrimitive (completeDensity t) t :=
  intervalIntegral.integral_hasDerivAt_right (completeDensity_continuous.intervalIntegrable _ _)
    completeDensity_continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    completeDensity_continuous.continuousAt

private lemma completePrimitive_continuous : Continuous completePrimitive :=
  continuous_iff_continuousAt.mpr fun t => (completePrimitive_hasDerivAt t).continuousAt

private def primeLogDensity (t : ℝ) : ℝ :=
  primeTail (Real.exp t) / Real.sqrt (Real.exp t) * Real.exp t

private lemma primeDensity_continuousOn :
    ContinuousOn (fun x : ℝ => primeTail x / Real.sqrt x) (Ici 1) :=
  prime_integrable.continuousOn_Ici_primitive_Ioi.div Real.continuous_sqrt.continuousOn
    (fun _ hx => (Real.sqrt_pos.mpr (zero_lt_one.trans_le (mem_Ici.mp hx))).ne')

/-- Anchoring the signed window at 5040 changes the late primitive by a fixed integral. -/
theorem signedPrimePrimitive_eq_from_5040 {T : ℝ} (hT : Real.log 5040 ≤ T) :
    signedPrimePrimitive T =
      (∫ x in 2..(5040 : ℝ), primeTail x / Real.sqrt x) +
        (∫ x in (5040 : ℝ)..Real.exp T, primeTail x / Real.sqrt x) := by
  have hle : (5040 : ℝ) ≤ Real.exp T := by
    simpa only [Real.exp_log (by norm_num : (0 : ℝ) < 5040)] using Real.exp_le_exp.mpr hT
  have hi {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
      IntervalIntegrable (fun x : ℝ => primeTail x / Real.sqrt x) volume a b :=
    (primeDensity_continuousOn.mono (fun _ hx => ha.trans ((uIcc_of_le hab ▸ hx).1))).intervalIntegrable
  exact (intervalIntegral.integral_add_adjacent_intervals
    (hi (by norm_num) (by norm_num : (2 : ℝ) ≤ 5040))
    (hi (by norm_num) hle)).symm

private lemma primeLogDensity_continuousOn : ContinuousOn primeLogDensity (Ici cutoff) := by
  have hm : MapsTo Real.exp (Ici cutoff) (Ici (1 : ℝ)) := fun _ hx =>
    (by norm_num : (1 : ℝ) ≤ 2).trans (two_le_exp_of_cutoff_le hx)
  exact (primeDensity_continuousOn.comp Real.continuous_exp.continuousOn hm).mul
    Real.continuous_exp.continuousOn

private lemma signedPrimePrimitive_log {T : ℝ} (hT : cutoff ≤ T) :
    signedPrimePrimitive T = ∫ t in cutoff..T, primeLogDensity t := by
  have hc := intervalIntegral.integral_comp_mul_deriv'
    (a := cutoff) (b := T) (f := Real.exp) (f' := Real.exp)
    (g := fun x => primeTail x / Real.sqrt x)
    (fun t _ => Real.hasDerivAt_exp t) Real.continuous_exp.continuousOn
    (primeDensity_continuousOn.mono (by
      rintro _ ⟨t, ht, rfl⟩
      exact (by norm_num : (1 : ℝ) ≤ 2).trans
        (two_le_exp_of_cutoff_le ((uIcc_of_le hT ▸ ht).1))))
  simpa only [cutoff, Real.exp_log (by norm_num : (0 : ℝ) < 2), Function.comp_apply,
    signedPrimePrimitive, primeLogDensity] using hc.symm

private lemma completeDensity_eq {t : ℝ} (ht : cutoff ≤ t) :
    completeDensity t = -(Q (Real.exp t) / Real.sqrt (Real.exp t) * Real.exp t) := by
  have hQ := complete_chebyshev_tail_identity chebyshev_error_kernel_integrable
    (two_le_exp_of_cutoff_le ht)
  change Q (Real.exp t) = _ at hQ
  have hU : U (Real.exp t) = -Q (Real.exp t) * Real.exp t := by
    rw [hQ, U]
    field_simp [(Real.exp_pos t).ne'] <;> ring
  rw [completeDensity, hU, show -t / 2 = -(t / 2) by ring, Real.exp_neg, Real.exp_half]
  ring

/-- The signed correction stays linear in log coordinates, with the same
theta and psi tails used in the arithmetic transform. -/
private lemma primitive_prime_power_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T, cutoff ≤ T →
      ‖completePrimitive T + signedPrimePrimitive T‖ ≤ C * T := by
  obtain ⟨D, hD⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let C := max D 0
  have hC : 0 ≤ C := le_max_right _ _
  have hcorr := (prime_power_window_correction.2 C
    (fun x _ => (hD x).trans (mul_le_mul_of_nonneg_right (le_max_left D 0)
      (Real.sqrt_nonneg x)))).1
  refine ⟨2 * C, by positivity, fun T hT => ?_⟩
  have hp : IntervalIntegrable primeLogDensity volume cutoff T :=
    (primeLogDensity_continuousOn.mono (fun _ ht => (uIcc_of_le hT ▸ ht).1)).intervalIntegrable
  have hf : IntervalIntegrable completeDensity volume cutoff T :=
    completeDensity_continuous.intervalIntegrable _ _
  have hg := hf.add hp
  have hpoint (t : ℝ) (ht : cutoff ≤ t) :
      ‖completeDensity t + primeLogDensity t‖ ≤ 2 * C := by
    have hs := Real.sqrt_pos.mpr (Real.exp_pos t)
    have hsquare : Real.exp t / Real.sqrt (Real.exp t) = Real.sqrt (Real.exp t) := by
      apply (div_eq_iff hs.ne').2
      rw [← pow_two, Real.sq_sqrt (Real.exp_nonneg t)]
    have hd := hcorr (Real.exp t) ((by norm_num : (1 : ℝ) ≤ 2).trans
      (two_le_exp_of_cutoff_le ht))
    have heq : completeDensity t + primeLogDensity t =
        -((Q (Real.exp t) - primeTail (Real.exp t)) * Real.sqrt (Real.exp t)) := by
      simp only [completeDensity_eq ht, primeLogDensity, div_mul_eq_mul_div, mul_div_assoc,
        hsquare]
      ring
    rw [heq, Real.norm_eq_abs, abs_neg, abs_of_nonneg (mul_nonneg hd.1 hs.le)]
    calc
      _ ≤ (2 * C / Real.sqrt (Real.exp t)) * Real.sqrt (Real.exp t) :=
        mul_le_mul_of_nonneg_right hd.2 hs.le
      _ = _ := div_mul_cancel₀ _ hs.ne'
  rw [signedPrimePrimitive_log hT, completePrimitive, ← intervalIntegral.integral_add hf hp]
  calc
    _ ≤ ∫ t in cutoff..T, ‖completeDensity t + primeLogDensity t‖ :=
      intervalIntegral.norm_integral_le_integral_norm hT
    _ ≤ ∫ _ in cutoff..T, 2 * C :=
      intervalIntegral.integral_mono_on hT hg.norm
        (continuous_const.intervalIntegrable _ _) (fun t ht => hpoint t ht.1)
    _ = (T - cutoff) * (2 * C) := by simp [intervalIntegral.integral_const, smul_eq_mul]
    _ ≤ 2 * C * T := by
      rw [mul_comm (2 * C) T]
      exact mul_le_mul_of_nonneg_right (sub_le_self _ cutoff_nonneg) (by positivity)

private lemma eventually_pow_le_exp (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, t ^ m ≤ Real.exp (ε * t) := by
  have h := (Asymptotics.isLittleO_iff.mp (isLittleO_pow_exp_pos_mul_atTop m hε))
    one_pos
  filter_upwards [h, eventually_ge_atTop (0 : ℝ)] with t ht ht0
  simpa only [one_mul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg ht0 m),
    abs_of_pos (Real.exp_pos _)] using ht

private lemma completePrimitive_growth {β : ℝ} (hβ : 1 / 2 ≤ β)
    (h : HasExponentBound β signedPrimePrimitive) : HasExponentBound β completePrimitive := by
  obtain ⟨D, hD, hgap⟩ := primitive_prime_power_bound
  intro ε hε
  obtain ⟨C, hC, hP⟩ := h ε hε
  refine ⟨D + C, add_nonneg hD hC, ?_⟩
  filter_upwards [hP, eventually_ge_atTop cutoff, eventually_pow_le_exp 1 hε] with t ht htlog htlin
  rw [pow_one] at htlin
  have hrate : Real.exp (ε * t) ≤ Real.exp ((β + ε - 1 / 2) * t) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (cutoff_nonneg.trans htlog))
  calc
    ‖completePrimitive t‖ = ‖(completePrimitive t + signedPrimePrimitive t) -
        signedPrimePrimitive t‖ := by rw [add_sub_cancel_right]
    _ ≤ ‖completePrimitive t + signedPrimePrimitive t‖ + ‖signedPrimePrimitive t‖ :=
      norm_sub_le _ _
    _ ≤ D * Real.exp ((β + ε - 1 / 2) * t) + C * Real.exp ((β + ε - 1 / 2) * t) :=
      add_le_add ((hgap t htlog).trans (mul_le_mul_of_nonneg_left (htlin.trans hrate) hD)) ht
    _ = _ := by ring

private lemma exponentBound_of_polynomial {β : ℝ} {f : ℝ → ℝ} {m : ℕ}
    (h : f =O[atTop] (fun t : ℝ => Real.exp ((β - 1 / 2) * t) * (1 + t) ^ m)) :
    HasExponentBound β f := by
  obtain ⟨C, hC, hb⟩ := Asymptotics.isBigO_iff'.mp h
  intro ε hε
  refine ⟨C * 2 ^ m, by positivity, ?_⟩
  filter_upwards [hb, eventually_ge_atTop (1 : ℝ), eventually_pow_le_exp m hε] with t ht ht1 hp
  have hnon : 0 ≤ (1 + t) ^ m := pow_nonneg (by linarith) _
  have ht' : ‖f t‖ ≤ C * (Real.exp ((β - 1 / 2) * t) * (1 + t) ^ m) := by
    simpa only [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), abs_of_nonneg hnon]
      using ht
  have hpow : (1 + t) ^ m ≤ 2 ^ m * Real.exp (ε * t) := calc
    _ ≤ (2 * t) ^ m := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ ≤ _ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left hp (by positivity)
  calc
    _ ≤ C * (Real.exp ((β - 1 / 2) * t) * (1 + t) ^ m) := ht'
    _ ≤ C * (Real.exp ((β - 1 / 2) * t) * (2 ^ m * Real.exp (ε * t))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (Real.exp_pos _).le) hC.le
    _ = (C * 2 ^ m) * (Real.exp ((β - 1 / 2) * t) * Real.exp (ε * t)) := by ring
    _ = _ := by rw [← Real.exp_add]; congr 2 <;> ring

private lemma kernel_continuous {g : ℝ → ℝ} (hg : Continuous g) (s : ℂ) :
    Continuous (EulerPoleObstruction.kernel g s) :=
  (show Continuous (fun t : ℝ => Complex.exp (-s * (t : ℂ))) by fun_prop).mul
    (Complex.continuous_ofReal.comp hg)

private lemma kernel_norm (g : ℝ → ℝ) (s : ℂ) (t : ℝ) :
    ‖EulerPoleObstruction.kernel g s t‖ = Real.exp (-s.re * t) * ‖g t‖ := by
  simp [EulerPoleObstruction.kernel, Complex.norm_exp, Complex.mul_re]

/-- Absolute convergence and the boundary limit for the damped primitive. -/
private lemma damped_primitive {β : ℝ} (h : HasExponentBound β completePrimitive)
    {s : ℂ} (hs : β < s.re) :
    IntegrableOn (EulerPoleObstruction.kernel completePrimitive (s - 1 / 2)) (Ioi cutoff) ∧
      Tendsto (EulerPoleObstruction.kernel completePrimitive (s - 1 / 2)) atTop (𝓝 0) := by
  let ε := (s.re - β) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨C, _, hC⟩ := h ε hε
  let K := EulerPoleObstruction.kernel completePrimitive (s - 1 / 2)
  have hK : Continuous K := kernel_continuous completePrimitive_continuous _
  have hmajor : ∀ᶠ t : ℝ in atTop, ‖K t‖ ≤ C * Real.exp (-ε * t) := by
    filter_upwards [hC] with t ht
    dsimp only [K]
    rw [kernel_norm]
    calc
      _ ≤ Real.exp (-(s - 1 / 2).re * t) *
          (C * Real.exp ((β + ε - 1 / 2) * t)) :=
        mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
      _ = C * (Real.exp (-(s - 1 / 2).re * t) * Real.exp ((β + ε - 1 / 2) * t)) := by ring
      _ = _ := by
        rw [← Real.exp_add]
        have hre : (s - 1 / 2).re = s.re - 1 / 2 := by
          have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
            simp only [Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
          simp only [hhalf, Complex.sub_re, Complex.ofReal_re]
        rw [hre]
        congr 2 <;> (dsimp only [ε]; ring)
  obtain ⟨R, hR⟩ := eventually_atTop.mp hmajor
  let V := max cutoff R
  have hV : cutoff ≤ V := le_max_left _ _
  have htail : IntegrableOn K (Ioi V) := by
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hε) V).const_mul C).mono'
      hK.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hR t ((le_max_right _ _).trans ht.le)
  have hhead : IntegrableOn K (Ioc cutoff V) :=
    hK.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  constructor
  · rw [← Ioc_union_Ioi_eq_Ioi hV]
    exact hhead.union htail
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hdecay : Tendsto (fun t : ℝ => Real.exp (-ε * t)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, neg_mul] using Real.tendsto_exp_neg_atTop_nhds_zero.comp
        ((tendsto_const_mul_atTop_of_pos hε).mpr tendsto_id)
    exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg (K t)) hmajor
      (by simpa only [mul_zero] using hdecay.const_mul C)

private def primitiveLaplace (s : ℂ) : ℂ :=
  ∫ t in Ioi cutoff, EulerPoleObstruction.kernel completePrimitive (s - 1 / 2) t

private lemma primitiveLaplace_analytic {β : ℝ} (h : HasExponentBound β completePrimitive) :
    AnalyticOnNhd ℂ primitiveLaplace {s : ℂ | β < s.re} := by
  intro s hs
  change β < s.re at hs
  let σ := (β + s.re) / 2
  have hσ : β < σ := by dsimp [σ]; linarith
  have hσs : σ < s.re := by dsimp [σ]; linarith
  let g (t : ℝ) := Real.exp (-(σ - 1 / 2) * t) * completePrimitive t
  have hg : IntegrableOn g (Ioi cutoff) := by
    have he : EulerPoleObstruction.kernel completePrimitive ((σ : ℂ) - 1 / 2) =
        (fun t : ℝ => (g t : ℂ)) := by
      funext t
      simp only [EulerPoleObstruction.kernel, g, Complex.ofReal_mul, Complex.ofReal_exp,
        Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat]
    have hi := (damped_primitive h (s := (σ : ℂ)) (by simpa using hσ)).1
    rw [he] at hi
    exact IntegrableOn.iff_ofReal.mpr hi
  have heq : primitiveLaplace =
      (fun z : ℂ => ∫ t in Ioi cutoff, EulerPoleObstruction.kernel g z t) ∘
        (fun z : ℂ => z - (σ : ℂ)) := by
    funext z
    change (∫ t in Ioi cutoff, EulerPoleObstruction.kernel completePrimitive (z - 1 / 2) t) =
      ∫ t in Ioi cutoff, EulerPoleObstruction.kernel g (z - (σ : ℂ)) t
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t _
    simp only [EulerPoleObstruction.kernel, g, Complex.ofReal_mul, Complex.ofReal_exp,
      Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat, ← mul_assoc, ← Complex.exp_add]
    congr 2 <;> ring
  rw [heq]
  have ha := EulerPoleObstruction.tail_analytic hg cutoff_nonneg (s - (σ : ℂ))
    (by simpa only [mem_setOf_eq, Complex.sub_re, Complex.ofReal_re] using sub_pos.mpr hσs)
  exact ha.comp (analyticAt_id.sub analyticAt_const)

private def completeHead (s : ℂ) : ℂ :=
  EulerPoleObstruction.finiteHead (fun t => U (Real.exp t)) 0 cutoff s

private def continuedTransform (s : ℂ) : ℂ :=
  completeHead s + (s - 1 / 2) * primitiveLaplace s

private lemma continuedTransform_analytic {β : ℝ} (h : HasExponentBound β completePrimitive) :
    AnalyticOnNhd ℂ continuedTransform {s : ℂ | β < s.re} := by
  have hhead : Differentiable ℂ completeHead :=
    EulerPoleObstruction.finiteHead_entire
      (U_exp_continuous.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
  intro s hs
  exact (hhead.analyticAt s).add
    ((analyticAt_id.sub analyticAt_const).mul (primitiveLaplace_analytic h s hs))

private lemma weighted_density (s : ℂ) (t : ℝ) :
    EulerPoleObstruction.kernel completeDensity (s - 1 / 2) t =
      EulerPoleObstruction.kernel (fun y => U (Real.exp y)) s t := by
  simp only [EulerPoleObstruction.kernel, completeDensity, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_ofNat,
    ← mul_assoc, ← Complex.exp_add]
  congr 2 <;> ring

/-- Integration by parts from log 2 to infinity, where both boundary terms vanish. -/
private lemma tail_integration_by_parts {β : ℝ} (h : HasExponentBound β completePrimitive)
    {s : ℂ} (hs : β < s.re)
    (hu : IntegrableOn (EulerPoleObstruction.kernel (fun t => U (Real.exp t)) s) (Ioi cutoff)) :
    (∫ t in Ioi cutoff, EulerPoleObstruction.kernel (fun y => U (Real.exp y)) s t) =
      (s - 1 / 2) * primitiveLaplace s := by
  let a : ℂ := s - 1 / 2
  let K := EulerPoleObstruction.kernel completePrimitive a
  let V := EulerPoleObstruction.kernel (fun t => U (Real.exp t)) s
  obtain ⟨hK, hlim⟩ := damped_primitive h hs
  have hd (t : ℝ) : HasDerivAt K (V t - a * K t) t := by
    have he := ((hasDerivAt_id t).ofReal_comp.const_mul (-a)).cexp
    have hp := he.mul (completePrimitive_hasDerivAt t).ofReal_comp
    convert hp using 1
    · rw [← weighted_density]
      dsimp only [K, V, EulerPoleObstruction.kernel, a, id_eq, Complex.ofReal_one]
      ring
  have hb : K cutoff = 0 := by simp [K, EulerPoleObstruction.kernel, completePrimitive]
  have hi : IntegrableOn (fun t => V t - a * K t) (Ioi cutoff) := hu.sub (hK.const_mul a)
  have hparts := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ => hd t) hi hlim
  rw [hb, sub_zero, integral_sub hu (hK.const_mul a), integral_const_mul] at hparts
  exact sub_eq_zero.mp hparts

private lemma continuedTransform_eq {β : ℝ} (hβ : β < 1)
    (h : HasExponentBound β completePrimitive) {s : ℂ} (hs : 1 < s.re) :
    continuedTransform s = CompleteMangoldtLaurent.transform s := by
  have hsource := CompleteMangoldtLaurent.transform_integral_and_zero_germs.1 s hs
  let V := EulerPoleObstruction.kernel (fun t => U (Real.exp t)) s
  have hi : IntegrableOn V (Ioi 0) := hsource.1
  have ht := hi.mono_set (Ioi_subset_Ioi cutoff_nonneg)
  have hsplit := setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (hi.mono_set Ioc_subset_Ioi_self) ht
  rw [Ioc_union_Ioi_eq_Ioi cutoff_nonneg] at hsplit
  change (∫ t in Ioi (0 : ℝ), V t) = completeHead s + (∫ t in Ioi cutoff, V t) at hsplit
  rw [tail_integration_by_parts h (hβ.trans hs) ht] at hsplit
  exact hsplit.symm.trans hsource.2

private lemma zetaOne_eq {s : ℂ} (hs : s ≠ 1) :
    riemannZeta₁ s = (s - 1) * riemannZeta s := by
  rw [riemannZeta_eq_inv_sub_mul hs, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs), one_mul]

private lemma zetaOne_deriv {s : ℂ} (hs : s ≠ 1) :
    deriv riemannZeta₁ s = riemannZeta s + (s - 1) * deriv riemannZeta s := by
  have heq : riemannZeta₁ =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
    filter_upwards [compl_singleton_mem_nhds hs] with z hz
    exact zetaOne_eq (by simpa only [mem_compl_iff, mem_singleton_iff] using hz)
  rw [heq.deriv_eq]
  have hd := ((hasDerivAt_id s).sub_const (1 : ℂ)).mul
    ((_root_.analyticAt_riemannZeta hs).differentiableAt.hasDerivAt)
  simpa only [id_eq, one_mul, add_comm] using hd.deriv

private def odeCoefficient (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) * s - 1 - s * (s - 1) * L s

private lemma zetaOne_is_solution {L : ℂ → ℂ} {s : ℂ} (hs : 1 < s.re)
    (hL : L s = CompleteMangoldtLaurent.transform s) :
    deriv riemannZeta₁ s = odeCoefficient L s * riemannZeta₁ s := by
  have hs0 : s ≠ 0 := by intro h; simp [h] at hs
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have hζ := riemannZeta_ne_zero_of_one_lt_re hs
  rw [zetaOne_deriv hs1, zetaOne_eq hs1, odeCoefficient, hL, CompleteMangoldtLaurent.transform]
  field_simp [hs0, sub_ne_zero.mpr hs1, hζ] <;> ring

/-- The growth exponent bounds the real part of every zero of the actual zeta function. -/
theorem zeta_zero_re_le_of_signedPrimePrimitive_exponent {β : ℝ}
    (hβ : 1 / 2 ≤ β) (hβ1 : β < 1) (h : HasExponentBound β signedPrimePrimitive)
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) : ρ.re ≤ β := by
  have hF := completePrimitive_growth hβ h
  let L := continuedTransform
  let G := odeCoefficient L
  let H : Set ℂ := {s | β < s.re}
  have hH : IsOpen H := isOpen_lt continuous_const Complex.continuous_re
  have hconn : IsPreconnected H := (convex_halfSpace_re_gt β).isPreconnected
  have hζ : AnalyticOnNhd ℂ riemannZeta₁ H :=
    fun s _ => differentiable_riemannZeta₁.analyticAt s
  have hG : AnalyticOnNhd ℂ G H := by
    intro s hs
    have hlinear : AnalyticAt ℂ
        (fun z : ℂ => ((1 + Real.eulerMascheroniConstant : ℝ) : ℂ) * z - 1) s :=
      (analyticAt_const.mul analyticAt_id).sub analyticAt_const
    exact hlinear.sub
      ((analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul
        (continuedTransform_analytic hF s hs))
  have htwo : 1 < (2 : ℂ).re := by norm_num
  have htwo1 : (2 : ℂ) ≠ 1 := by norm_num
  have hbase : riemannZeta₁ 2 ≠ 0 := by
    rw [zetaOne_eq htwo1]
    exact mul_ne_zero (sub_ne_zero.mpr htwo1) (riemannZeta_ne_zero_of_one_lt_re htwo)
  have hlocal : deriv riemannZeta₁ =ᶠ[𝓝 (2 : ℂ)] (fun s => G s * riemannZeta₁ s) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds htwo]
      with s hs
    exact zetaOne_is_solution hs (continuedTransform_eq hβ1 hF hs)
  have hfree := (local_logarithmic_equation_zero_free hH hconn hζ hG
    (show (2 : ℂ) ∈ H from hβ1.trans htwo) hbase hlocal).2
  by_contra! hr
  have hρ1 : ρ ≠ 1 := fun he => riemannZeta_one_ne_zero (he ▸ hρ)
  exact hfree ρ hr (by rw [zetaOne_eq hρ1, hρ, mul_zero])

/-- A fixed polynomial factor allows the same zero boundary, including at beta = 1/2. -/
theorem zeta_zero_re_le_of_signedPrimePrimitive_polynomial {β : ℝ} {m : ℕ}
    (hβ : 1 / 2 ≤ β) (hβ1 : β < 1)
    (h : signedPrimePrimitive =O[atTop]
      (fun t : ℝ => Real.exp ((β - 1 / 2) * t) * (1 + t) ^ m))
    {ρ : ℂ} (hρ : riemannZeta ρ = 0) : ρ.re ≤ β :=
  zeta_zero_re_le_of_signedPrimePrimitive_exponent hβ hβ1 (exponentBound_of_polynomial h) hρ

/-- Any fixed polynomial growth of the actual signed primitive implies RH. -/
theorem riemannHypothesis_of_signedPrimePrimitive_polynomial {m : ℕ}
    (h : signedPrimePrimitive =O[atTop] (fun t : ℝ => (1 + t) ^ m)) :
    RiemannHypothesis := by
  refine golden_right_half_strip_implies_rh (fun ρ hρ hright _ => ?_)
  have hb : signedPrimePrimitive =O[atTop]
      (fun t : ℝ => Real.exp (((1 / 2 : ℝ) - 1 / 2) * t) * (1 + t) ^ m) := by simpa using h
  exact (not_lt_of_ge
    (zeta_zero_re_le_of_signedPrimePrimitive_polynomial le_rfl (by norm_num) hb hρ)) hright

end D5.S3.Weil.Mertens.IntegratedExplicit.DraftSignedPrimePrimitiveStrip
