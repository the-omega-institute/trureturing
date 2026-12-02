/- GID: D5/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhTuran
   generality: G
   mirror-B: D5/B/S3/Analytic/Hyperbolic/BariczBhayoVuorinenArcsinhTuran
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A strict entropy gap proves the unit-step Turán inequality for generalized arcsinh. -/

import D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhConcavity
import D5.S3.Arith.AbsoluteValues.Heights.PrekopaLeindler
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! The entropy gap under interpolation yields the strict midpoint inequality for arcsinh. -/

noncomputable section

namespace D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhTuran

open MeasureTheory Set
open BariczBhayoVuorinenArcsinhConcavity
open scoped ENNReal

private def entropy (q : ℝ) : ℝ :=
  -q * Real.log q - (1 - q) * Real.log (1 - q)

private lemma entropy_pos {q : ℝ} (hq : 0 < q) (hq1 : q < 1) : 0 < entropy q := by
  unfold entropy
  have hcomp : 0 < 1 - q := sub_pos.mpr hq1
  have hlog : Real.log q < 0 := Real.log_neg hq hq1
  have hlog' : Real.log (1 - q) < 0 := Real.log_neg hcomp (by linarith)
  nlinarith [mul_pos hq (neg_pos.mpr hlog), mul_pos hcomp (neg_pos.mpr hlog')]

private lemma entropy_le_log {q r : ℝ} (hq : 0 < q) (hq1 : q < 1) (hr : 0 < r) :
    entropy q + q * Real.log r ≤ Real.log (1 + r) := by
  have hc : 0 < 1 - q := sub_pos.mpr hq1
  have hs : 1 - q + q = 1 := sub_add_cancel 1 q
  have hu : 0 < 1 / (1 - q) := one_div_pos.mpr hc
  have hv : 0 < r / q := div_pos hr hq
  have hmean := Real.geom_mean_le_arith_mean2_weighted hc.le hq.le hu.le hv.le hs
  have hsum : (1 - q) * (1 / (1 - q)) + q * (r / q) = 1 + r := by
    field_simp
  rw [hsum] at hmean
  have h := Real.log_le_log
    (mul_pos (Real.rpow_pos_of_pos hu _) (Real.rpow_pos_of_pos hv _)) hmean
  rw [Real.log_mul (Real.rpow_pos_of_pos hu _).ne' (Real.rpow_pos_of_pos hv _).ne',
    Real.log_rpow hu, Real.log_rpow hv, Real.log_div one_ne_zero hc.ne',
    Real.log_div hr.ne' hq.ne', Real.log_one] at h
  unfold entropy
  nlinarith only [h]

private def weight (r : ℝ) : ℝ := r / (1 + r)

private lemma weight_compl {r : ℝ} (hr : 0 < r) : 1 - weight r = 1 / (1 + r) := by
  have hden : 1 + r ≠ 0 := by positivity
  unfold weight
  field_simp
  ring

private lemma weight_pos {r : ℝ} (hr : 0 < r) : 0 < weight r := by
  unfold weight
  positivity

private lemma weight_lt_one {r : ℝ} (hr : 0 < r) : weight r < 1 := by
  rw [← sub_pos, weight_compl hr]
  positivity

private lemma entropy_weight_eq {r : ℝ} (hr : 0 < r) :
    entropy (weight r) + weight r * Real.log r = Real.log (1 + r) := by
  have hden : 0 < 1 + r := by positivity
  have hlog : Real.log (weight r) = Real.log r - Real.log (1 + r) :=
    Real.log_div hr.ne' hden.ne'
  have hlog' : Real.log (1 - weight r) = -Real.log (1 + r) := by
    rw [weight_compl hr, Real.log_div one_ne_zero hden.ne', Real.log_one, zero_sub]
  rw [entropy, hlog, hlog']
  ring

private def logKernel (p s : ℝ) : ℝ :=
  s - Real.log (1 + Real.exp (p * s)) / p

private def kernel (p s : ℝ) : ℝ := Real.exp (logKernel p s)

private lemma logKernel_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (hq1 : q < 1) (s : ℝ) :
    logKernel p s ≤ (1 - q) * s - entropy q / p := by
  have h := entropy_le_log hq hq1 (Real.exp_pos (p * s))
  rw [Real.log_exp] at h
  unfold logKernel
  have hdiv := div_le_div_of_nonneg_right h hp.le
  have hqt : (q * (p * s)) / p = q * s := by
    field_simp
  rw [add_div, hqt] at hdiv
  linarith only [hdiv]

private lemma logKernel_eq {p : ℝ} (hp : 0 < p) (s : ℝ) :
    logKernel p s = (1 - weight (Real.exp (p * s))) * s -
      entropy (weight (Real.exp (p * s))) / p := by
  have h := entropy_weight_eq (Real.exp_pos (p * s))
  rw [Real.log_exp] at h
  rw [logKernel, ← h]
  field_simp
  ring

private def reciprocalGap (a b p₀ p₁ : ℝ) : ℝ :=
  a / p₀ + b / p₁ - 1 / (a * p₀ + b * p₁)

private lemma reciprocalGap_pos {a b p₀ p₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hne : p₀ ≠ p₁) :
    0 < reciprocalGap a b p₀ p₁ := by
  have hm : 0 < a * p₀ + b * p₁ := by positivity
  have h : reciprocalGap a b p₀ p₁ =
      a * b * (p₀ - p₁) ^ 2 / (p₀ * p₁ * (a * p₀ + b * p₁)) := by
    unfold reciprocalGap
    field_simp
    linear_combination (a + b + 1) * p₀ * p₁ * hab
  rw [h]
  exact div_pos (mul_pos (mul_pos ha hb) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne)))
    (by positivity)

private def penalized (m gap s : ℝ) : ℝ :=
  Real.exp (logKernel m s - gap * entropy (weight (Real.exp (m * s))))

/-- The same entropy weight at both endpoints gives a common pointwise upper bound. -/
private lemma kernel_interpolation {a b p₀ p₁ : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (u v : ℝ) :
    kernel p₀ u ^ a * kernel p₁ v ^ b ≤
      penalized (a * p₀ + b * p₁) (reciprocalGap a b p₀ p₁) (a * u + b * v) := by
  let m := a * p₀ + b * p₁
  let z := a * u + b * v
  let q := weight (Real.exp (m * z))
  have hm : 0 < m := by dsimp [m]; positivity
  have hq : 0 < q := weight_pos (Real.exp_pos _)
  have hq1 : q < 1 := weight_lt_one (Real.exp_pos _)
  have hu := mul_le_mul_of_nonneg_left (logKernel_le hp₀ hq hq1 u) ha.le
  have hv := mul_le_mul_of_nonneg_left (logKernel_le hp₁ hq hq1 v) hb.le
  have hz : logKernel m z = (1 - q) * z - entropy q / m := logKernel_eq hm z
  rw [kernel, kernel, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
  change _ ≤ Real.exp (logKernel m z - reciprocalGap a b p₀ p₁ * entropy q)
  apply Real.exp_le_exp.mpr
  rw [hz]
  calc
    _ ≤ a * ((1 - q) * u - entropy q / p₀) + b * ((1 - q) * v - entropy q / p₁) := by
      simpa [mul_comm] using add_le_add hu hv
    _ = _ := by
      dsimp [z, reciprocalGap, m]
      ring

private lemma kernel_measurable (p : ℝ) : Measurable (kernel p) := by
  unfold kernel logKernel
  fun_prop

private lemma penalized_measurable (p gap : ℝ) : Measurable (penalized p gap) := by
  unfold penalized logKernel entropy weight
  fun_prop

private lemma penalized_lt_kernel (p : ℝ) {gap : ℝ} (hgap : 0 < gap) (s : ℝ) :
    penalized p gap s < kernel p s := by
  have hent := entropy_pos (weight_pos (Real.exp_pos (p * s)))
    (weight_lt_one (Real.exp_pos (p * s)))
  exact Real.exp_lt_exp.mpr (sub_lt_self _ (mul_pos hgap hent))

private lemma kernel_integrableOn {p : ℝ} (hp : 0 < p) (c : ℝ) :
    IntegrableOn (kernel p) (Iic c) := by
  refine (integrableOn_exp_Iic c).mono' (kernel_measurable p).aestronglyMeasurable ?_
  filter_upwards with s
  rw [kernel, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  apply Real.exp_le_exp.mpr
  have hlog := Real.log_nonneg (show 1 ≤ 1 + Real.exp (p * s) by linarith [Real.exp_pos (p * s)])
  exact sub_le_self _ (div_nonneg hlog hp.le)

private lemma arcsinh_eq_integral_kernel {p x : ℝ} (hx : 0 < x) :
    arcsinh p x = ∫ s, (Iic (Real.log x)).indicator (kernel p) s := by
  rw [integral_indicator measurableSet_Iic, arcsinh, intervalIntegral.integral_of_le hx.le,
    ← Real.exp_log hx, ← Real.image_exp_Iic]
  rw [Real.log_exp]
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Iic
    (fun s _ => (Real.hasDerivAt_exp s).hasDerivWithinAt)
    Real.exp_injective.injOn]
  refine setIntegral_congr_fun measurableSet_Iic fun s _ => ?_
  have hbase : 0 < 1 + Real.exp (p * s) := by positivity
  change |Real.exp s| * (1 + Real.exp s ^ p) ^ (-1 / p) = kernel p s
  rw [abs_of_pos (Real.exp_pos s), ← Real.exp_mul, mul_comm s p,
    Real.rpow_def_of_pos hbase, kernel, logKernel, ← Real.exp_add]
  congr 1
  ring

private lemma arcsinh_interpolation {a b p₀ p₁ x : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) (hp₀ : 0 < p₀) (hp₁ : 0 < p₁) (hne : p₀ ≠ p₁) (hx : 0 < x) :
    arcsinh p₀ x ^ a * arcsinh p₁ x ^ b < arcsinh (a * p₀ + b * p₁) x := by
  let m := a * p₀ + b * p₁
  let gap := reciprocalGap a b p₀ p₁
  let c := Real.log x
  let f := (Iic c).indicator (kernel p₀)
  let g := (Iic c).indicator (kernel p₁)
  let k := (Iic c).indicator (kernel m)
  let h := (Iic c).indicator (penalized m gap)
  have hm : 0 < m := by dsimp [m]; positivity
  have hgap : 0 < gap := reciprocalGap_pos ha hb hab hp₀ hp₁ hne
  have fi : Integrable f := (integrable_indicator_iff measurableSet_Iic).2 (kernel_integrableOn hp₀ c)
  have gi : Integrable g := (integrable_indicator_iff measurableSet_Iic).2 (kernel_integrableOn hp₁ c)
  have ki : Integrable k := (integrable_indicator_iff measurableSet_Iic).2 (kernel_integrableOn hm c)
  have fn (s : ℝ) : 0 ≤ f s := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) s
  have gn (s : ℝ) : 0 ≤ g s := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) s
  have hn (s : ℝ) : 0 ≤ h s := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) s
  have hmeas : Measurable h := (penalized_measurable m gap).indicator measurableSet_Iic
  have hlt (s : ℝ) (hs : s ∈ Iic c) : h s < k s := by
    simpa only [h, k, indicator_of_mem hs] using penalized_lt_kernel m hgap s
  have hle (s : ℝ) : h s ≤ k s := by
    by_cases hs : s ∈ Iic c
    · exact (hlt s hs).le
    · simp [h, k, indicator_of_notMem hs]
  have hi : Integrable h := ki.mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun s => by simpa [Real.norm_eq_abs, abs_of_nonneg (hn s)] using hle s)
  have hstrict : (∫ s, h s) < ∫ s, k s := by
    rw [← sub_pos, ← integral_sub ki hi]
    apply (integral_pos_iff_support_of_nonneg (fun s => sub_nonneg.mpr (hle s)) (ki.sub hi)).2
    have hsupp : Ioc (c - 1) c ⊆ Function.support (k - h) := by
      intro s hs
      exact (sub_pos.mpr (hlt s hs.2)).ne'
    exact (by simp : 0 < volume (Ioc (c - 1) c)).trans_le (measure_mono hsupp)
  have hpoint (u v : ℝ) : f u ^ a * g v ^ b ≤ h (a * u + b * v) := by
    by_cases hu : u ∈ Iic c
    · by_cases hv : v ∈ Iic c
      · have hz : a * u + b * v ∈ Iic c := by
          rw [mem_Iic]
          calc
            _ ≤ a * c + b * c :=
              add_le_add (mul_le_mul_of_nonneg_left hu ha.le) (mul_le_mul_of_nonneg_left hv hb.le)
            _ = c := by rw [← add_mul, hab, one_mul]
        simpa only [f, g, h, indicator_of_mem hu, indicator_of_mem hv, indicator_of_mem hz] using
          kernel_interpolation ha hb hp₀ hp₁ u v
      · simpa [g, indicator_of_notMem hv, Real.zero_rpow hb.ne'] using hn (a * u + b * v)
    · simpa [f, indicator_of_notMem hu, Real.zero_rpow ha.ne'] using hn (a * u + b * v)
  have fm : Measurable f := (kernel_measurable p₀).indicator measurableSet_Iic
  have gm : Measurable g := (kernel_measurable p₁).indicator measurableSet_Iic
  have hPL := Real.prekopaLeindler ha hb hab
    (f := ENNReal.ofReal ∘ f) (g := ENNReal.ofReal ∘ g) (h := ENNReal.ofReal ∘ h)
    (ENNReal.measurable_ofReal.comp fm)
    (ENNReal.measurable_ofReal.comp gm)
    (ENNReal.measurable_ofReal.comp hmeas)
    (fun u v => by
      simpa only [Function.comp_apply, smul_eq_mul, ENNReal.ofReal_rpow_of_nonneg (fn u) ha.le,
        ENNReal.ofReal_rpow_of_nonneg (gn v) hb.le,
        ENNReal.ofReal_mul (Real.rpow_nonneg (fn u) a)] using
        ENNReal.ofReal_le_ofReal (hpoint u v))
  simp only [Function.comp_apply] at hPL
  rw [← ofReal_integral_eq_lintegral_ofReal fi (ae_of_all _ fn),
    ← ofReal_integral_eq_lintegral_ofReal gi (ae_of_all _ gn),
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fn) ha.le,
    ENNReal.ofReal_rpow_of_nonneg (integral_nonneg gn) hb.le,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (integral_nonneg fn) a)] at hPL
  have hbound := (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn)).mp hPL
  rw [arcsinh_eq_integral_kernel hx, arcsinh_eq_integral_kernel hx, arcsinh_eq_integral_kernel hx]
  exact hbound.trans_lt hstrict

/-- The unit-step Turán clause of Baricz–Bhayo–Vuorinen, Conjecture 2.4. -/
theorem result (p x : ℝ) (hp : 1 < p) (hx : 0 < x) (_hx₁ : x < 1) :
    arcsinh (p - 1) x * arcsinh (p + 1) x < arcsinh p x ^ 2 := by
  have hmid : (1 / 2 : ℝ) * (p - 1) + (1 / 2 : ℝ) * (p + 1) = p := by ring
  have h := arcsinh_interpolation (a := 1 / 2) (b := 1 / 2) (p₀ := p - 1) (p₁ := p + 1)
    (by norm_num) (by norm_num) (by norm_num) (sub_pos.mpr hp)
    (by linarith) (by linarith) hx
  rw [hmid] at h
  have hn₀ : 0 ≤ arcsinh (p - 1) x := by
    rw [arcsinh_eq_integral_kernel hx]
    exact integral_nonneg fun s => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) s
  have hn₁ : 0 ≤ arcsinh (p + 1) x := by
    rw [arcsinh_eq_integral_kernel hx]
    exact integral_nonneg fun s => indicator_nonneg (fun _ _ => (Real.exp_pos _).le) s
  rw [← Real.mul_rpow hn₀ hn₁, ← Real.sqrt_eq_rpow] at h
  have hs := Real.sqrt_nonneg (arcsinh (p - 1) x * arcsinh (p + 1) x)
  have hsq := pow_lt_pow_left₀ h hs (by norm_num : (2 : ℕ) ≠ 0)
  rwa [Real.sq_sqrt (mul_nonneg hn₀ hn₁)] at hsq

end D5.S3.Analytic.Hyperbolic.BariczBhayoVuorinenArcsinhTuran
