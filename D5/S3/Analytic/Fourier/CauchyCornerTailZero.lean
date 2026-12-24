/- GID: D5/S3/Analytic/Fourier/CauchyCornerTailZero
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerTailZero
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact full trace norm of the zero-regularizer Cauchy input tail. -/

import D5.S3.Analytic.Fourier.CauchyCornerTailContinuity
import D5.S3.Quantum.Analysis.TraceClass.Banach
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # Exact trace norm at zero regularization -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set NullConeGravity HilbertSchmidt
open scoped ENNReal ComplexConjugate ComplexOrder InnerProductSpace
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
    · rfl
    · simp [neg_div]
  have hi : InjOn (rate c d e) S := by
    intro x hx y hy h
    have he : c / (x + d) = c / (y + d) := add_right_cancel h
    have hp := (div_eq_div_iff (hden x hx).ne' (hden y hy).ne').1 he
    have hz : c * (x - y) = 0 := by linear_combination -hp
    exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hc.ne')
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
      ring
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
    · have ha : 0 < 2 * rate c d e x := mul_pos (by norm_num) (hr x hx)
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
        show E x = _ from indicator_of_mem hx _]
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
  dsimp only [E]
  rw [integral_indicator hS, ← hval, ← integral_Ioc_eq_integral_Ioo,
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
        _ = _ := by simp [hb.le]
    rw [middle, indicator_of_mem hp, Complex.norm_real, Real.norm_of_nonneg
      (integral_nonneg fun _ => Real.exp_nonneg _)]
    change _ ≤ (b - 1) ^ 2 * (f p.1 * f p.2)
    dsimp only [f]
    rw [indicator_of_mem hp.1, indicator_of_mem hp.2, ← Real.exp_add]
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
      · rw [feature, indicator_of_mem (show (p.1, x) ∈ Ioi 0 ×ˢ S from ⟨hp.1, hx⟩),
          indicator_of_mem (show (p.2, x) ∈ Ioi 0 ×ˢ S from ⟨hp.2, hx⟩), indicator_of_mem hx,
          Complex.conj_ofReal, ← Complex.ofReal_mul]
        congr 1
        rw [show ∀ w a b : ℝ, w * a * (w * b) = w ^ 2 * (a * b) by intros; ring,
          ← Real.exp_add]
        congr 2
        ring
      · simp [feature, hx]
    have h := (chart_integral (e := e) hc hS hden (fun r => Real.exp (-(p.1 + p.2) * r))).2
    rw [himage] at h
    simp_rw [heq]
    rw [middle, indicator_of_mem hp, integral_indicator hS, integral_complex_ofReal, h]
  · have h : p.1 ∉ Ioi (0 : ℝ) ∨ p.2 ∉ Ioi (0 : ℝ) := not_and_or.mp (fun h => hp ⟨h.1, h.2⟩)
    rcases h with h | h <;> simp [middle, hp, feature, h]

private theorem cross_kernel {m N c k : ℝ} (hc : 0 < c) (hk : 0 < k) (hkN : k < N)
    (p : ℝ × ℝ) :
    tailKernel 0 m (Ioi N) p = Complex.I *
      ∫ t, conj (feature c k (-1) (Ioo 0 m) (t, p.1)) *
        feature c (-k) 1 (Ioi N) (t, p.2) := by
  by_cases hu : p.1 ∈ Ioo (0 : ℝ) m
  · by_cases hv : p.2 ∈ Ioi N
    · have hx : 0 < p.1 + k := add_pos hu.1 hk
      have hy : 0 < p.2 - k := sub_pos.mpr (hkN.trans hv)
      have huv : 0 < p.1 + p.2 := by linarith
      let a := rate c k (-1) p.1 + rate c (-k) 1 p.2
      have ha : a = c * (p.1 + p.2) / ((p.1 + k) * (p.2 - k)) := by
        change c / (p.1 + k) + (-1) + (c / (p.2 - k) + 1) = _
        field_simp [hx.ne', hy.ne']
        ring
      have hap : 0 < a := by rw [ha]; positivity
      have heq (t : ℝ) :
          conj (feature c k (-1) (Ioo 0 m) (t, p.1)) *
            feature c (-k) 1 (Ioi N) (t, p.2) =
          (Ioi 0).indicator (fun t => (↑(weight c k p.1 * weight c (-k) p.2 *
            Real.exp (-a * t)) : ℂ)) t := by
        by_cases ht : t ∈ Ioi (0 : ℝ)
        · unfold feature
          rw [indicator_of_mem (show (t, p.1) ∈ Ioi 0 ×ˢ Ioo 0 m from ⟨ht, hu⟩),
            indicator_of_mem (show (t, p.2) ∈ Ioi 0 ×ˢ Ioi N from ⟨ht, hv⟩),
            indicator_of_mem ht, Complex.conj_ofReal, ← Complex.ofReal_mul]
          congr 1
          rw [mul_mul_mul_comm, ← Real.exp_add]
          congr 2
          dsimp [a]
          ring
        · simp [feature, ht]
      simp_rw [heq]
      rw [integral_indicator measurableSet_Ioi, integral_complex_ofReal, integral_const_mul,
        exp_ray hap]
      have hquot : weight c k p.1 * weight c (-k) p.2 * a⁻¹ = (p.1 + p.2)⁻¹ := by
        rw [ha, weight, weight, ← sub_eq_add_neg]
        rw [div_mul_div_comm, ← sq, Real.sq_sqrt hc.le]
        field_simp
      rw [hquot, tailKernel, indicator_of_mem (show p ∈ Ioo 0 m ×ˢ Ioi N from ⟨hu, hv⟩)]
      simp only [CauchyCornerTrace.denom, Complex.ofReal_zero, zero_sub, inv_neg,
        mul_inv_rev, Complex.inv_I, mul_neg, neg_neg, Complex.ofReal_inv, Complex.ofReal_add]
      exact mul_comm _ _
    · simp [tailKernel, feature, indicator_apply, hv]
  · simp [tailKernel, feature, indicator_apply, hu]

private theorem abs_cross {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {A B : E →L[ℂ] E} (hGram : A * star A = B * star B) :
    CFC.abs (star A * B) = star B * B := by
  change CFC.sqrt (star (star A * B) * (star A * B)) = star B * B
  apply CFC.sqrt_unique _ (star_mul_self_nonneg B)
  simp only [star_mul, star_star]
  calc
    _ = star B * (B * star B) * B := by simp only [mul_assoc]
    _ = star B * (A * star A) * B := by rw [hGram]
    _ = _ := by simp only [mul_assoc]

private theorem traceNorm_cross {F G : ℝ × ℝ → ℂ}
    (hF : MemLp F 2 volPair) (hG : MemLp G 2 volPair)
    (hGram : integralKernelOp vol F hF * star (integralKernelOp vol F hF) =
      integralKernelOp vol G hG * star (integralKernelOp vol G hG)) :
    let A := integralKernelOp vol F hF
    let B := integralKernelOp vol G hG
    ∃ h : IsTraceClass (star A * B),
      traceNorm (star A * B) h = ∫ p, ‖G p‖ ^ 2 ∂volPair := by
  intro A B
  change A * star A = B * star B at hGram
  have hA : IsHilbertSchmidt A := integralKernelOp_hilbertSchmidt vol F hF
  have hB : IsHilbertSchmidt B := integralKernelOp_hilbertSchmidt vol G hG
  have hT : IsTraceClass (star A * B) :=
    isTraceClass_mul_of_isHilbertSchmidt (isHilbertSchmidt_star hA) hB
  have hS : IsTraceClass (star B * B) := isTraceClass_star_mul_self_of_isHilbertSchmidt hB
  let Line := Lp ℂ 2 vol
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology Line := Lp.SecondCountableTopology
  obtain ⟨w, basis, hw⟩ := exists_hilbertBasis ℂ Line
  let : Countable w :=
    (CountableBasisPort.countable_of_orthonormal (hw ▸ basis.orthonormal)).to_subtype
  have htrace := integralKernelOp_trace_star_mul vol basis G hG
  change trace (star B * B) hS = _ at htrace
  refine ⟨hT, ?_⟩
  rw [traceNorm_eq_of_hilbertBasis hT basis, abs_cross hGram,
    ← Complex.re_tsum (summable_trace_diagonal_of_isTraceClass hS basis),
    ← trace_eq_of_hilbertBasis_of_nonneg (star_mul_self_nonneg B) hS basis, htrace,
    Complex.ofReal_re]

private theorem log_chart {m N H k b : ℝ} (hm : 0 < m) (hN : 0 < N) (hH : 0 ≤ H)
    (hsq : H ^ 2 = m * (N + m)) (hk : 0 < k) (hkdef : k = H - m)
    (hbdef : b = 1 + 2 * m / k) :
    Real.log b / 2 = Real.log (Real.sqrt (1 + m / N) + Real.sqrt (m / N)) := by
  have hx : Real.sqrt (1 + m / N) = Real.sqrt (N + m) / Real.sqrt N := by
    rw [show 1 + m / N = (N + m) / N by field_simp, Real.sqrt_div (by positivity)]
  have hy := Real.sqrt_div hm.le N
  have hprod : Real.sqrt m * Real.sqrt (N + m) = H := by
    rw [← Real.sqrt_mul hm.le, ← hsq, Real.sqrt_sq hH]
  have hb : b = (Real.sqrt (1 + m / N) + Real.sqrt (m / N)) ^ 2 := by
    rw [hx, hy, ← add_div, div_pow, Real.sq_sqrt hN.le, add_sq, Real.sq_sqrt (by positivity),
      Real.sq_sqrt hm.le, hbdef, hkdef]
    have he : 2 * Real.sqrt (N + m) * Real.sqrt m = 2 * H := by
      rw [mul_assoc, mul_comm (Real.sqrt (N + m)), hprod]
    rw [he]
    field_simp [hN.ne', show H - m ≠ 0 from hkdef ▸ hk.ne']
    nlinarith only [hsq]
  rw [hb, Real.log_pow]
  push_cast
  ring

/-- The zero-regularizer Cauchy tail on complex Lebesgue L² has the exact full trace norm,
including the empty output interval when `m = 0`. -/
theorem cauchy_corner_tail_zero_trace_norm (m N : ℝ) (hm : 0 ≤ m) (hN : 0 < N) :
    ∃ (hK : MemLp (tailKernel 0 m (Ioi N)) 2 volPair)
      (hD : IsTraceClass (integralKernelOp vol (tailKernel 0 m (Ioi N)) hK)),
      traceNorm (integralKernelOp vol (tailKernel 0 m (Ioi N)) hK) hD =
        Real.log (Real.sqrt (1 + m / N) + Real.sqrt (m / N)) := by
  obtain ⟨hK, _, hD, _, _, _⟩ := cauchy_corner_tail_regularizer_trace_norm 0 0 m N hm hN
  refine ⟨hK, hD, ?_⟩
  rcases hm.eq_or_lt with hm | hm
  · have hz : integralKernelOp vol (tailKernel 0 m (Ioi N)) hK = 0 := by
      ext1 f
      apply Lp.ext
      filter_upwards [integralKernelOp_ae vol _ hK f, Lp.coeFn_zero ℂ 2 vol] with x hx hx0
      simpa [← hm, tailKernel, hx0] using hx
    calc
      _ = traceNorm (0 : Lp ℂ 2 vol →L[ℂ] Lp ℂ 2 vol) isTraceClass_zero := by congr 1
      _ = _ := by simp [← hm, traceNorm_zero]
  let H := Real.sqrt (m * (N + m))
  have hH : 0 ≤ H := Real.sqrt_nonneg _
  have hsq : H ^ 2 = m * (N + m) := Real.sq_sqrt (by positivity)
  let k := H - m
  have hk : 0 < k := by
    dsimp [k]
    nlinarith [mul_pos hm hN]
  have hkn : k < N := by
    dsimp [k]
    nlinarith [mul_pos hN (show 0 < N + m by positivity)]
  let b := 1 + 2 * m / k
  have hb : 1 < b := lt_add_of_pos_right _ (by positivity)
  let c := 2 * H
  have hc : 0 < c := by dsimp [c, k] at hk ⊢; linarith
  have hc0 : c / k = b + 1 := by
    dsimp only [c, b]
    field_simp [hk.ne']
    dsimp [k]
    ring
  have hcm : c / (m + k) = 2 := by
    rw [show m + k = H by dsimp [k]; ring]
    exact mul_div_cancel_right₀ 2 (show H ≠ 0 by dsimp [c] at hc; positivity)
  have hcN : c / (N - k) = b - 1 := by
    dsimp [b, c]
    rw [add_sub_cancel_left]
    apply (div_eq_div_iff (sub_pos.mpr hkn).ne' hk.ne').2
    dsimp [k]
    nlinarith only [hsq]
  have hU (u : ℝ) : u ∈ Ioo 0 m ↔ 0 < u + k ∧ rate c k (-1) u ∈ Ioo 1 b := by
    have hmk : 0 < m + k := add_pos hm hk
    have hbU (hu : 0 < u + k) : rate c k (-1) u ∈ Ioo 1 b ↔ u ∈ Ioo 0 m := by
      have hlo := div_lt_div_iff_of_pos_left hc hmk hu
      have hhi := div_lt_div_iff_of_pos_left hc hu hk
      rw [hcm] at hlo
      rw [hc0] at hhi
      simp only [rate, mem_Ioo]
      constructor
      · intro ⟨hl, hh⟩
        exact ⟨by linarith [hhi.mp (by linarith)], by linarith [hlo.mp (by linarith)]⟩
      · intro ⟨hl, hh⟩
        exact ⟨by linarith [hlo.mpr (by linarith)], by linarith [hhi.mpr (by linarith)]⟩
    exact ⟨fun h => ⟨add_pos h.1 hk, (hbU (add_pos h.1 hk)).2 h⟩, fun h => (hbU h.1).1 h.2⟩
  have hV (v : ℝ) : v ∈ Ioi N ↔ 0 < v + -k ∧ rate c (-k) 1 v ∈ Ioo 1 b := by
    have hNb : 0 < N - k := sub_pos.mpr hkn
    have hbV (hv : 0 < v - k) : rate c (-k) 1 v ∈ Ioo 1 b ↔ v ∈ Ioi N := by
      have h := div_lt_div_iff_of_pos_left hc hv hNb
      rw [hcN] at h
      simp only [rate, ← sub_eq_add_neg, mem_Ioo, mem_Ioi]
      have hp : 0 < c / (v - k) := div_pos hc hv
      exact ⟨fun he => by linarith [h.mp (by linarith [he.2])],
        fun he => ⟨by linarith, by linarith [h.mpr (by linarith)]⟩⟩
    exact ⟨fun h => ⟨by linarith [show N < v from h], (hbV (by linarith [show N < v from h])).2 h⟩,
      fun h => (hbV (by linarith [h.1])).1 h.2⟩
  have hUden (x : ℝ) (hx : x ∈ Ioo 0 m) : 0 < x + k := ((hU x).1 hx).1
  have hVden (x : ℝ) (hx : x ∈ Ioi N) : 0 < x + -k := ((hV x).1 hx).1
  have hUi := rate_image hc (by norm_num) hU
  have hVi := rate_image hc le_rfl hV
  obtain ⟨hF, _⟩ := feature_energy hc hb measurableSet_Ioo hUden hUi
  obtain ⟨hG, hEG⟩ := feature_energy hc hb measurableSet_Ioi hVden hVi
  let F := integralKernelOp vol _ hF
  let G := integralKernelOp vol _ hG
  have hM := middle_memLp hb
  have hGram : F * star F = G * star G :=
    (middle_gram hc measurableSet_Ioo hUden hUi hF hM).symm.trans
      (middle_gram hc measurableSet_Ioi hVden hVi hG hM)
  obtain ⟨hT, hn⟩ := traceNorm_cross hF hG hGram
  have hscaled (K : ℝ × ℝ → ℂ) (h : MemLp K 2 volPair) :
      integralKernelOp vol (fun p => Complex.I * K p) (h.const_smul Complex.I) =
        Complex.I • integralKernelOp vol K h := by
    have hsum := kernelOp_weighted_sum (fun _ : Fin 1 => K) (fun _ => h)
      (fun _ => Complex.I) (by
        simp only [Fin.sum_univ_one]
        exact h.const_smul Complex.I)
    simpa only [Fin.sum_univ_one] using hsum
  change traceNorm (star F * G) hT = _ at hn
  have hop : integralKernelOp vol (tailKernel 0 m (Ioi N)) hK = Complex.I • (star F * G) := by
    dsimp only [F, G]
    rw [ContinuousLinearMap.star_eq_adjoint, integralKernelOp_adjoint, ← smul_mul_assoc, ← hscaled]
    exact integralKernelOp_comp vol _ _ _ hK _ hG (.of_forall (fun p => by
      rw [cross_kernel hc hk hkn, ← integral_const_mul]
      simp only [mul_assoc]))
  calc
    _ = traceNorm (Complex.I • (star F * G)) (isTraceClass_smul Complex.I hT) := by congr 1
    _ = Real.log b / 2 := by rw [traceNorm_smul Complex.I hT, Complex.norm_I, one_mul, hn, hEG]
    _ = _ := log_chart hm hN hH hsq hk rfl rfl

end D5.S3.Analytic.Fourier.CauchyCornerTailZero
