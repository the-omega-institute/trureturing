/- GID: D5/S3/Analytic/Fourier/CauchyCornerTailZero
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerTailZero
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact full trace norm of the zero-regularizer Cauchy input tail. -/

import D5.S3.Analytic.Fourier.CauchyCornerTailContinuity
import D5.S3.Quantum.Analysis.TraceClass.LogRegularization
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Exact trace norm at zero regularization -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set NullConeGravity HilbertSchmidt
open scoped ENNReal ComplexConjugate
open D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem

namespace D5.S3.Analytic.Fourier.CauchyCornerTailZero

open CauchyCornerTail (tailKernel)
open CauchyCornerTailContinuity (cauchy_corner_tail_regularizer_trace_norm)

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)

private def rate (c d e x : ℝ) : ℝ := c / (x + d) + e

private def weight (c d x : ℝ) : ℝ := Real.sqrt c / (x + d)

private theorem chart_integral {c d e : ℝ} (hc : 0 < c) {S : Set ℝ}
    (hS : MeasurableSet S) (hden : ∀ x ∈ S, 0 < x + d) (g : ℝ → ℝ) :
    (IntegrableOn g (rate c d e '' S) ↔
      IntegrableOn (fun x => weight c d x ^ 2 * g (rate c d e x)) S) ∧
    (∫ r in rate c d e '' S, g r) =
      ∫ x in S, weight c d x ^ 2 * g (rate c d e x) := by
  have hd (x : ℝ) (hx : x ∈ S) :
      HasDerivWithinAt (rate c d e) (-(c / (x + d) ^ 2)) S x := by
    apply HasDerivAt.hasDerivWithinAt
    convert (((hasDerivAt_const x c).div ((hasDerivAt_id x).add_const d)
      (hden x hx).ne').add_const e) using 1
    ring
  have hi : InjOn (rate c d e) S := by
    intro x hx y hy h
    have he : c / (x + d) = c / (y + d) := add_right_cancel h
    have hp := (div_eq_div_iff (hden x hx).ne' (hden y hy).ne').1 he
    nlinarith [mul_eq_zero.mp (show c * (x - y) = 0 by linear_combination -hp) |>.resolve_left hc.ne']
  have he (x : ℝ) (_ : x ∈ S) :
      |-(c / (x + d) ^ 2)| • g (rate c d e x) =
        weight c d x ^ 2 * g (rate c d e x) := by
    rw [abs_neg, abs_of_nonneg (by positivity), smul_eq_mul, weight, div_pow,
      Real.sq_sqrt hc.le]
  exact ⟨(integrableOn_image_iff_integrableOn_abs_deriv_smul hS hd hi g).trans
      (integrableOn_congr_fun he hS),
    (integral_image_eq_integral_abs_deriv_smul hS hd hi g).trans
      (setIntegral_congr_fun hS he)⟩

private theorem rate_image {c d e b : ℝ} {S : Set ℝ} (hc : 0 < c) (he : e ≤ 1)
    (hS : ∀ x : ℝ, x ∈ S ↔ 0 < x + d ∧ rate c d e x ∈ Ioo 1 b) :
    rate c d e '' S = Ioo 1 b := by
  ext r
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ((hS x).1 hx).2
  · intro hr
    have hp : 0 < r - e := sub_pos.mpr (he.trans_lt hr.1)
    let x := c / (r - e) - d
    have hx : x + d = c / (r - e) := sub_add_cancel _ _
    have hrate : rate c d e x = r := by
      rw [rate, hx]
      field_simp
      <;> ring
    exact ⟨x, (hS x).2 ⟨hx ▸ div_pos hc hp, hrate ▸ hr⟩, hrate⟩

private def feature (c d e : ℝ) (S : Set ℝ) : ℝ × ℝ → ℂ :=
  (Ioi 0 ×ˢ S).indicator fun p =>
    (↑(weight c d p.2 * Real.exp (-(rate c d e p.2) * p.1)) : ℂ)

private theorem feature_measurable (c d e : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (feature c d e S) := by
  apply Measurable.indicator _ (measurableSet_Ioi.prod hS)
  unfold weight rate
  fun_prop

private theorem exp_ray {a : ℝ} (ha : 0 < a) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) = a⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr ha)]
  simp [div_eq_mul_inv]

private theorem feature_energy {c d e b : ℝ} (hc : 0 < c) (hb : 1 < b)
    {S : Set ℝ} (hS : MeasurableSet S) (hden : ∀ x ∈ S, 0 < x + d)
    (himage : rate c d e '' S = Ioo 1 b) :
    MemLp (feature c d e S) 2 volPair ∧
      (∫ p, ‖feature c d e S p‖ ^ 2 ∂volPair) = Real.log b / 2 := by
  let g (r : ℝ) := (2 * r)⁻¹
  have hg : IntegrableOn g (Ioo 1 b) := by
    apply (ContinuousOn.integrableOn_Icc (f := g) ?_).mono_set Ioo_subset_Icc_self
    apply continuousOn_const.mul continuousOn_id |>.inv₀
    intro r hr
    exact mul_ne_zero (by norm_num) (zero_lt_one.trans_le hr.1).ne'
  obtain ⟨hint, hval⟩ := chart_integral hc hS hden g
  rw [himage] at hint hval
  have hr (x : ℝ) (hx : x ∈ S) : 0 < rate c d e x := by
    have hm : rate c d e x ∈ Ioo 1 b := himage ▸ mem_image_of_mem _ hx
    exact zero_lt_one.trans hm.1
  let E := S.indicator (fun x => weight c d x ^ 2 * g (rate c d e x))
  have hsec (x : ℝ) : Integrable (fun t => ‖feature c d e S (t, x)‖ ^ 2) vol ∧
      (∫ t, ‖feature c d e S (t, x)‖ ^ 2) = E x := by
    by_cases hx : x ∈ S
    · have ha : 0 < 2 * rate c d e x := by positivity
      have heq (t : ℝ) : ‖feature c d e S (t, x)‖ ^ 2 =
          (Ioi 0).indicator (fun t => weight c d x ^ 2 *
            Real.exp (-(2 * rate c d e x) * t)) t := by
        by_cases ht : t ∈ Ioi (0 : ℝ)
        · rw [feature, indicator_of_mem (show (t, x) ∈ Ioi 0 ×ˢ S from ⟨ht, hx⟩),
            indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow,
            ← Real.exp_nat_mul]
          push_cast
          ring_nf
        · simp [feature, ht]
      simp_rw [heq]
      refine ⟨(integrable_indicator_iff measurableSet_Ioi).2
        ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul _), ?_⟩
      rw [integral_indicator measurableSet_Ioi, integral_const_mul, exp_ray ha,
        E, indicator_of_mem hx]
    · simp [feature, E, hx]
  have hmeas := (feature_measurable c d e hS).norm.pow_const 2
  have hI : Integrable (fun p => ‖feature c d e S p‖ ^ 2) volPair := by
    refine (integrable_prod_iff' hmeas.aestronglyMeasurable).2
      ⟨.of_forall fun x => (hsec x).1, ?_⟩
    simp_rw [Real.norm_of_nonneg (sq_nonneg _), (hsec _).2]
    exact (integrable_indicator_iff hS).2 (hint.mp hg)
  refine ⟨(memLp_two_iff_integrable_sq_norm
    (feature_measurable c d e hS).aestronglyMeasurable).2 hI, ?_⟩
  rw [integral_prod_symm _ hI]
  simp_rw [(hsec _).2]
  rw [E, integral_indicator hS, ← hval, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hb.le]
  simp only [g, mul_inv]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one (zero_lt_one.trans hb),
    div_one]
  ring

private def middle (b : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Ioi 0 ×ˢ Ioi 0).indicator
    (fun p => (↑(∫ r in Ioo 1 b, Real.exp (-(p.1 + p.2) * r)) : ℂ)) p

private theorem middle_memLp {b : ℝ} (hb : 1 < b) : MemLp (middle b) 2 volPair := by
  have hm : Measurable (middle b) := by
    apply Measurable.indicator _ (measurableSet_Ioi.prod measurableSet_Ioi)
    apply Complex.continuous_ofReal.measurable.comp
    exact (show Measurable (fun q : (ℝ × ℝ) × ℝ =>
      Real.exp (-(q.1.1 + q.1.2) * q.2)) by fun_prop).stronglyMeasurable.integral_prod_right.measurable
  let f := (Ioi 0).indicator (fun t : ℝ => Real.exp (-(2 : ℝ) * t))
  have hf : Integrable f vol := (integrable_indicator_iff measurableSet_Ioi).2
    (integrableOn_exp_mul_Ioi (by norm_num) 0)
  rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
  refine ((hf.smul_prod hf).const_mul ((b - 1) ^ 2)).mono'
    (hm.norm.pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  · have ht : 0 < p.1 + p.2 := add_pos hp.1 hp.2
    have hbound : (∫ r in Ioo 1 b, Real.exp (-(p.1 + p.2) * r)) ≤
        (b - 1) * Real.exp (-(p.1 + p.2)) := by
      have hI : IntegrableOn (fun r => Real.exp (-(p.1 + p.2) * r)) (Ioo 1 b) :=
        (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht) 1).mono_set fun _ hr => hr.1
      calc
        _ ≤ ∫ _ in Ioo 1 b, Real.exp (-(p.1 + p.2)) :=
          setIntegral_mono_on hI (integrableOn_const (by simp [Real.volume_Ioo]))
            measurableSet_Ioo fun r hr => Real.exp_le_exp.mpr (by nlinarith [hr.1])
        _ = _ := by simp [Real.volume_Ioo, ENNReal.toReal_ofReal hb.le.sub_nonneg, mul_comm]
    rw [middle, indicator_of_mem hp, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg fun _ => Real.exp_nonneg _)]
    change _ ≤ (b - 1) ^ 2 * (f p.1 * f p.2)
    rw [f, indicator_of_mem hp.1, indicator_of_mem hp.2, ← Real.exp_add]
    convert pow_le_pow_left₀ (integral_nonneg fun _ => Real.exp_nonneg _) hbound 2 using 1
    rw [mul_pow, ← Real.exp_nat_mul]
    push_cast
    ring_nf
  · rw [middle, indicator_of_notMem hp, norm_zero, zero_pow (by decide)]
    exact mul_nonneg (sq_nonneg _) (mul_nonneg
      (indicator_nonneg (fun _ _ => Real.exp_nonneg _) _)
      (indicator_nonneg (fun _ _ => Real.exp_nonneg _) _))

private theorem middle_gram {c d e b : ℝ} (hc : 0 < c) {S : Set ℝ}
    (hS : MeasurableSet S) (hden : ∀ x ∈ S, 0 < x + d)
    (himage : rate c d e '' S = Ioo 1 b)
    (hF : MemLp (feature c d e S) 2 volPair) (hM : MemLp (middle b) 2 volPair) :
    integralKernelOp vol (middle b) hM =
      integralKernelOp vol (feature c d e S) hF * star (integralKernelOp vol (feature c d e S) hF) := by
  rw [ContinuousLinearMap.star_eq_adjoint, integralKernelOp_adjoint]
  refine integralKernelOp_comp vol _ _ _ hM hF (KernelSections.memLp_conj_swap vol hF)
    (.of_forall fun p => ?_)
  by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)
  · have heq (x : ℝ) : feature c d e S (p.1, x) * conj (feature c d e S (p.2, x)) =
        (S.indicator (fun x => (↑(weight c d x ^ 2 *
          Real.exp (-(p.1 + p.2) * rate c d e x)) : ℂ))) x := by
      by_cases hx : x ∈ S
      · rw [feature, feature, indicator_of_mem (show (p.1, x) ∈ Ioi 0 ×ˢ S from ⟨hp.1, hx⟩),
          indicator_of_mem (show (p.2, x) ∈ Ioi 0 ×ˢ S from ⟨hp.2, hx⟩), indicator_of_mem hx,
          Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        rw [show ∀ w a b : ℝ, w * a * (w * b) = w ^ 2 * (a * b) by intros; ring,
          ← Real.exp_add]
        congr 2
        ring
      · simp [feature, hx]
    have h := (chart_integral hc hS hden (fun r => Real.exp (-(p.1 + p.2) * r))).2
    rw [himage] at h
    simp_rw [heq]
    rw [middle, indicator_of_mem hp, integral_indicator hS, integral_complex_ofReal, h]
  · have h : p.1 ∉ Ioi (0 : ℝ) ∨ p.2 ∉ Ioi (0 : ℝ) := by simpa using hp
    rcases h with h | h <;> simp [middle, hp, feature, h]

end D5.S3.Analytic.Fourier.CauchyCornerTailZero
