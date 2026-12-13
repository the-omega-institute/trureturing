/- GID: D5/S3/Analytic/Fourier/CauchyCornerTailContinuity
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerTailContinuity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Full trace-norm continuity in the real regularizer of a Cauchy input tail. -/

import D5.S3.Analytic.Fourier.CauchyCornerTail
import D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernelLinearity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Trace-norm continuity of a Cauchy corner tail -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set NullConeGravity HilbertSchmidt
open scoped ENNReal
open D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem

namespace D5.S3.Analytic.Fourier.CauchyCornerTailContinuity

open CauchyCornerTail (tailKernel cauchy_corner_tail_trace)
open CauchyCornerTrace (denom denom_re)

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)
local notation "tailK(" a "," m "," N ")" => tailKernel a m (Ioi N)

private theorem kernel_memLp (a m : ℝ) {N : ℝ} (hN : 0 < N) :
    MemLp (tailK(a, m, N)) 2 volPair := by
  have hmeas : Measurable (tailK(a, m, N)) := by
    apply Measurable.indicator _ (measurableSet_Ioo.prod measurableSet_Ioi)
    unfold denom
    fun_prop
  let f := (Ioo 0 m).indicator (fun _ => (1 : ℝ))
  let g := (Ioi N).indicator (fun v : ℝ => (v ^ 2)⁻¹)
  have hf : Integrable f vol := (integrable_indicator_iff measurableSet_Ioo).2
    (integrableOn_const (by simp [Real.volume_Ioo]))
  have hg : Integrable g vol := by
    apply (integrable_indicator_iff measurableSet_Ioi).2
    refine (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hN).congr_fun ?_ measurableSet_Ioi
    intro v hv
    change v ^ (-(2 : ℝ)) = (v ^ 2)⁻¹
    rw [Real.rpow_neg (hN.le.trans (mem_Ioi.mp hv).le)]
    norm_cast
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine (hf.smul_prod hg).mono' (hmeas.norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun p => ?_)
  change ‖‖tailK(a, m, N) p‖ ^ 2‖ ≤ f p.1 * g p.2
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hp : p ∈ Ioo 0 m ×ˢ Ioi N
  · have hu : 0 < p.1 := hp.1.1
    have hv : 0 < p.2 := hN.trans hp.2
    have him : (denom a p.1 p.2).im = -(p.1 + p.2) := by
      simp [denom, Complex.sub_im, Complex.mul_im]
    simp only [tailKernel, indicator_of_mem hp, norm_inv, inv_pow, Complex.sq_norm,
      Complex.normSq_apply, denom_re, him, f, g, indicator_of_mem hp.1,
      indicator_of_mem hp.2, one_mul]
    apply inv_anti₀ (sq_pos_of_pos hv)
    nlinarith [mul_nonneg hu.le hv.le]
  · rw [tailKernel, indicator_of_notMem hp, norm_zero, zero_pow (by decide)]
    exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun _ _ => by positivity) _)

private def feature (s : ℝ) (S : Set ℝ) (p : ℝ × ℝ) : ℂ :=
  (Ioi 0 ×ˢ S).indicator (fun q : ℝ × ℝ =>
    (↑(Real.sqrt q.1 * Real.exp (-(q.2 + s) * q.1)) : ℂ)) p

private theorem feature_measurable (s : ℝ) {S : Set ℝ} (hS : MeasurableSet S) :
    Measurable (feature s S) := by
  apply Measurable.indicator _ (measurableSet_Ioi.prod hS)
  fun_prop

private theorem feature_section (s t : ℝ) {S : Set ℝ} (ht : 0 < t) :
    (fun x => ‖feature s S (t, x)‖ ^ 2) =
      S.indicator (fun x => (t * Real.exp (-(2 * t) * s)) * Real.exp (-(2 * t) * x)) := by
  funext x
  by_cases hx : x ∈ S
  · rw [feature, indicator_of_mem (show (t, x) ∈ Ioi 0 ×ˢ S from ⟨ht, hx⟩),
      indicator_of_mem hx, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_pow, Real.sq_sqrt ht.le, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    dsimp only
    congr 2
    push_cast
    ring
  · simp [feature, hx]

private theorem feature_energy (s : ℝ) {S : Set ℝ} (hS : MeasurableSet S)
    {energy : ℝ → ℝ} (he : IntegrableOn energy (Ioi 0))
    (hsection : ∀ t : ℝ, 0 < t →
      IntegrableOn (fun x => Real.exp (-(2 * t) * x)) S ∧
      (t * Real.exp (-(2 * t) * s)) * (∫ x in S, Real.exp (-(2 * t) * x)) = energy t) :
    MemLp (feature s S) 2 volPair ∧
      (∫ p, ‖feature s S p‖ ^ 2 ∂volPair) = ∫ t in Ioi 0, energy t := by
  have hm := feature_measurable s hS
  have hsec (t : ℝ) : Integrable (fun x => ‖feature s S (t, x)‖ ^ 2) vol ∧
      (∫ x, ‖feature s S (t, x)‖ ^ 2) = (Ioi 0).indicator energy t := by
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [feature_section s t ht, indicator_of_mem ht, integral_indicator hS,
        integral_const_mul]
      exact ⟨(integrable_indicator_iff hS).2 ((hsection t ht).1.const_mul _),
        (hsection t ht).2⟩
    · simp [feature, ht]
  have hI : Integrable (fun p => ‖feature s S p‖ ^ 2) volPair := by
    refine (integrable_prod_iff (hm.norm.pow_const 2).aestronglyMeasurable).2
      ⟨.of_forall fun t => (hsec t).1, ?_⟩
    simp_rw [Real.norm_of_nonneg (sq_nonneg _), (hsec _).2]
    exact (integrable_indicator_iff measurableSet_Ioi).2 he
  refine ⟨(memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).2 hI, ?_⟩
  rw [integral_prod _ hI]
  simp_rw [(hsec _).2, integral_indicator measurableSet_Ioi]

private theorem output_energy {m N : ℝ} (hm : 0 ≤ m) (hN : 0 < N) :
    MemLp (feature (N / 2) (Ioo 0 m)) 2 volPair ∧
      (∫ p, ‖feature (N / 2) (Ioo 0 m) p‖ ^ 2 ∂volPair) = m / (N * (N + 2 * m)) := by
  have hNm : 0 < N + 2 * m := by linarith
  have h₁ := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hN) 0
  have h₂ := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hNm) 0
  have hsection (t : ℝ) (ht : 0 < t) :
      IntegrableOn (fun x => Real.exp (-(2 * t) * x)) (Ioo 0 m) ∧
      (t * Real.exp (-(2 * t) * (N / 2))) * (∫ x in Ioo 0 m, Real.exp (-(2 * t) * x)) =
        (Real.exp (-N * t) - Real.exp (-(N + 2 * m) * t)) / 2 := by
    have hb : -(2 * t) < 0 := by linarith
    have hi := integrableOn_exp_mul_Ioi hb 0
    refine ⟨hi.mono_set (fun _ hx => hx.1), ?_⟩
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hm,
      ← intervalIntegral.integral_Ioi_sub_Ioi hi hm, integral_exp_mul_Ioi hb,
      integral_exp_mul_Ioi hb, mul_zero, Real.exp_zero, neg_div_neg_eq]
    rw [show -(2 * t) * (N / 2) = -N * t by ring]
    have hexp : Real.exp (-N * t) * Real.exp (-(2 * t) * m) =
        Real.exp (-(N + 2 * m) * t) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]
    field_simp
    ring
  obtain ⟨hF, hEF⟩ := feature_energy (N / 2) measurableSet_Ioo
    ((h₁.sub h₂).div_const (2 : ℝ)) hsection
  refine ⟨hF, ?_⟩
  rw [hEF, integral_div]
  simp only [Pi.sub_apply]
  rw [integral_sub h₁ h₂,
    integral_exp_mul_Ioi (neg_lt_zero.mpr hN), integral_exp_mul_Ioi (neg_lt_zero.mpr hNm)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  field_simp
  ring

private theorem input_energy {N : ℝ} (hN : 0 < N) :
    MemLp (feature (-(N / 2)) (Ioi N)) 2 volPair ∧
      (∫ p, ‖feature (-(N / 2)) (Ioi N) p‖ ^ 2 ∂volPair) = 1 / (2 * N) := by
  have hsection (t : ℝ) (ht : 0 < t) :
      IntegrableOn (fun x => Real.exp (-(2 * t) * x)) (Ioi N) ∧
      (t * Real.exp (-(2 * t) * (-(N / 2)))) * (∫ x in Ioi N, Real.exp (-(2 * t) * x)) =
        Real.exp (-N * t) / 2 := by
    have hb : -(2 * t) < 0 := by linarith
    refine ⟨integrableOn_exp_mul_Ioi hb N, ?_⟩
    rw [integral_exp_mul_Ioi hb, neg_div_neg_eq]
    have hexp : Real.exp (-(2 * t) * (-(N / 2))) * Real.exp (-(2 * t) * N) =
        Real.exp (-N * t) := by rw [← Real.exp_add]; congr 1; ring
    rw [← hexp]
    field_simp
  obtain ⟨hG, hEG⟩ := feature_energy (-(N / 2)) measurableSet_Ioi
    ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hN) 0).div_const (2 : ℝ)) hsection
  refine ⟨hG, ?_⟩
  rw [hEG, integral_div, integral_exp_mul_Ioi (neg_lt_zero.mpr hN)]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq]
  ring

private def phase (a t : ℝ) : ℂ := Complex.exp (Complex.I * (↑(-a * t) : ℂ))

private def multiplier (a c t : ℝ) : ℂ :=
  Complex.I * (phase a t - phase c t) / (t : ℂ)

private theorem multiplier_bound (a c : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖multiplier a c t‖ ≤ |a - c| := by
  let x := -(a - c) * t
  have hp : phase a t = phase c t * Complex.exp (Complex.I * (x : ℂ)) := by
    rw [phase, phase, ← Complex.exp_add]
    congr 1
    push_cast
    dsimp [x]
    push_cast
    ring
  rw [multiplier, hp, ← mul_sub_one, norm_div, norm_mul, norm_mul, Complex.norm_I, one_mul,
    phase, Complex.norm_exp_I_mul_ofReal, one_mul, Complex.norm_real, Real.norm_of_nonneg ht.le]
  apply (div_le_iff₀ ht).2
  calc
    _ ≤ ‖x‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = |a - c| * t := by simp [x, Real.norm_eq_abs, abs_of_pos ht]

private theorem laplace (a u v : ℝ) (h : 0 < u + v) :
    IntegrableOn (fun t : ℝ => Complex.I * Complex.exp
      (-(↑(u + v) + Complex.I * (a : ℂ)) * (t : ℂ))) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), Complex.I * Complex.exp
      (-(↑(u + v) + Complex.I * (a : ℂ)) * (t : ℂ))) = (denom a u v)⁻¹ := by
  let z := -(↑(u + v) + Complex.I * (a : ℂ))
  have hz : z.re < 0 := by
    simp only [z, Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
    exact neg_lt_zero.mpr h
  have hz0 : z ≠ 0 := fun he => by simp [he] at hz
  refine ⟨(integrableOn_exp_mul_complex_Ioi hz 0).const_mul _, ?_⟩
  change (∫ t in Ioi (0 : ℝ), Complex.I * Complex.exp (z * (t : ℂ))) = _
  rw [integral_const_mul, integral_exp_mul_complex_Ioi hz]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  have he : z = -Complex.I * denom a u v := by
    dsimp [z, denom]
    push_cast
    linear_combination -(↑u + ↑v) * Complex.I_mul_I
  rw [he]
  have hden : denom a u v ≠ 0 := fun hd => hz0 (by simp [he, hd])
  field_simp [Complex.I_ne_zero]

private theorem kernel_product (a c m N : ℝ) (hN : 0 < N) (p : ℝ × ℝ) :
    (tailK(a, m, N) - tailK(c, m, N)) p = ∫ t, feature (N / 2) (Ioo 0 m) (t, p.1) *
      (multiplier a c t * feature (-(N / 2)) (Ioi N) (t, p.2)) := by
  by_cases hu : p.1 ∈ Ioo (0 : ℝ) m
  · by_cases hv : p.2 ∈ Ioi N
    · have hs : 0 < p.1 + p.2 := add_pos hu.1 (hN.trans hv)
      obtain ⟨ha, hia⟩ := laplace a p.1 p.2 hs
      obtain ⟨hc, hic⟩ := laplace c p.1 p.2 hs
      let E (r t : ℝ) := Complex.I * Complex.exp
        (-(↑(p.1 + p.2) + Complex.I * (r : ℂ)) * (t : ℂ))
      have he (t : ℝ) : feature (N / 2) (Ioo 0 m) (t, p.1) *
          (multiplier a c t * feature (-(N / 2)) (Ioi N) (t, p.2)) =
          (Ioi 0).indicator (fun t => E a t - E c t) t := by
        by_cases ht : t ∈ Ioi (0 : ℝ)
        · rw [feature, feature,
            indicator_of_mem (show (t, p.1) ∈ Ioi 0 ×ˢ Ioo 0 m from ⟨ht, hu⟩),
            indicator_of_mem (show (t, p.2) ∈ Ioi 0 ×ˢ Ioi N from ⟨ht, hv⟩),
            indicator_of_mem ht]
          dsimp only
          have ht0 : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (mem_Ioi.mp ht).ne'
          have hsqrt : (↑(Real.sqrt t) : ℂ) ^ 2 = (t : ℂ) := by
            exact_mod_cast Real.sq_sqrt (mem_Ioi.mp ht).le
          have hE (r : ℝ) :
              E r t = Complex.I * phase r t *
                (↑(Real.exp (-(p.1 + N / 2) * t)) : ℂ) *
                (↑(Real.exp (-(p.2 + -(N / 2)) * t)) : ℂ) := by
            simp only [E, phase, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
            congr 2
            push_cast
            ring
          let f : ℂ := ↑(Real.exp (-(p.1 + N / 2) * t))
          let g : ℂ := ↑(Real.exp (-(p.2 + -(N / 2)) * t))
          rw [hE a, hE c, multiplier]
          simp only [Complex.ofReal_mul]
          change (↑(Real.sqrt t) * f) *
              (Complex.I * (phase a t - phase c t) / (t : ℂ) * (↑(Real.sqrt t) * g)) =
            Complex.I * phase a t * f * g - Complex.I * phase c t * f * g
          calc
            _ = (↑(Real.sqrt t) : ℂ) ^ 2 *
                (Complex.I * (phase a t - phase c t) / (t : ℂ)) * f * g := by ring
            _ = _ := by
              rw [hsqrt]
              field_simp
        · simp [feature, ht]
      simp_rw [he]
      rw [integral_indicator measurableSet_Ioi, integral_sub ha hc, hia, hic]
      simp [tailKernel, indicator_of_mem (show p ∈ Ioo 0 m ×ˢ Ioi N from ⟨hu, hv⟩)]
    · simp [tailKernel, feature, indicator_apply, hv]
  · simp [tailKernel, feature, indicator_apply, hu]

private theorem kernel_op_sub {A B : ℝ × ℝ → ℂ}
    (hA : MemLp A 2 volPair) (hB : MemLp B 2 volPair) :
    integralKernelOp vol (A - B) (hA.sub hB) =
      integralKernelOp vol A hA - integralKernelOp vol B hB := by
  let kernels : Fin 2 → ℝ × ℝ → ℂ := ![A, B]
  let weights : Fin 2 → ℂ := ![1, -1]
  have hk (i : Fin 2) : MemLp (kernels i) 2 volPair := by
    fin_cases i
    · exact hA
    · exact hB
  have he (p : ℝ × ℝ) : (A - B) p = ∑ i, weights i * kernels i p := by
    simp [Fin.sum_univ_two, kernels, weights, sub_eq_add_neg]
  have hsum := (hA.sub hB).ae_eq (.of_forall he)
  rw [integralKernelOp_congr_ae vol (hA.sub hB) hsum (.of_forall he),
    kernelOp_weighted_sum kernels hk weights hsum]
  ext1 f
  simp [Fin.sum_univ_two, kernels, weights, sub_eq_add_neg]

private theorem difference_bound (a c : ℝ) {m N : ℝ} (hm : 0 ≤ m) (hN : 0 < N)
    (hA : MemLp (tailK(a, m, N)) 2 volPair) (hC : MemLp (tailK(c, m, N)) 2 volPair) :
    ∃ hD : IsTraceClass (integralKernelOp vol (tailK(a, m, N)) hA -
        integralKernelOp vol (tailK(c, m, N)) hC),
      traceNorm (integralKernelOp vol (tailK(a, m, N)) hA -
        integralKernelOp vol (tailK(c, m, N)) hC) hD ≤
          |a - c| / (2 * N) * Real.sqrt (2 * m / (N + 2 * m)) := by
  let F : ℝ × ℝ → ℂ := fun p => feature (N / 2) (Ioo 0 m) p.swap
  let G : ℝ × ℝ → ℂ := fun p => multiplier a c p.1 * feature (-(N / 2)) (Ioi N) p
  obtain ⟨hF', hEF'⟩ := output_energy hm hN
  obtain ⟨hG', hEG'⟩ := input_energy hN
  have hF : MemLp F 2 volPair := hF'.comp_measurePreserving measurePreserving_swap
  have hEF : (∫ p, ‖F p‖ ^ 2 ∂volPair) = m / (N * (N + 2 * m)) :=
    (integral_prod_swap fun p => ‖feature (N / 2) (Ioo 0 m) p‖ ^ 2).trans hEF'
  have hGm : Measurable G := by
    apply Measurable.mul _ (feature_measurable _ measurableSet_Ioi)
    unfold multiplier phase
    fun_prop
  have hpoint (p : ℝ × ℝ) :
      ‖G p‖ ^ 2 ≤ |a - c| ^ 2 * ‖feature (-(N / 2)) (Ioi N) p‖ ^ 2 := by
    by_cases ht : p.1 ∈ Ioi (0 : ℝ)
    · dsimp only [G]
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (multiplier_bound a c ht) 2) (sq_nonneg _)
    · have hz : feature (-(N / 2)) (Ioi N) p = 0 :=
        indicator_of_notMem (fun hp => ht hp.1) _
      simp [G, hz]
  have hmajor := (KernelSections.kernel_sq_integrable vol hG').const_mul (|a - c| ^ 2)
  have hGint := hmajor.mono' (hGm.norm.pow_const 2).aestronglyMeasurable
    (.of_forall fun p => (Real.norm_of_nonneg (sq_nonneg _)).trans_le (hpoint p))
  have hG : MemLp G 2 volPair :=
    (memLp_two_iff_integrable_sq_norm hGm.aestronglyMeasurable).2 hGint
  have hEG := integral_mono hGint hmajor hpoint
  rw [integral_const_mul, hEG'] at hEG
  have hop := (kernel_op_sub hA hC).symm.trans
    (integralKernelOp_comp vol _ F G (hA.sub hC) hF hG
      (.of_forall (kernel_product a c m N hN)))
  have hHSF := integralKernelOp_hilbertSchmidt vol F hF
  have hHSG := integralKernelOp_hilbertSchmidt vol G hG
  have hprod := isTraceClass_mul_of_isHilbertSchmidt hHSF hHSG
  let Line := Lp ℂ 2 vol
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology Line := Lp.SecondCountableTopology
  obtain ⟨s, b, hb⟩ := exists_hilbertBasis ℂ Line
  let : Countable s :=
    (CountableBasisPort.countable_of_orthonormal (hb ▸ b.orthonormal)).to_subtype
  have hnorm := traceNorm_mul_le_of_isHilbertSchmidt hHSF hHSG hprod b
  rw [integralKernelOp_basis_sq vol b, integralKernelOp_basis_sq vol b, hEF] at hnorm
  refine ⟨hop.symm ▸ hprod, ?_⟩
  calc
    _ = traceNorm _ hprod := by congr 1
    _ ≤ _ := hnorm
    _ ≤ Real.sqrt (m / (N * (N + 2 * m))) *
        Real.sqrt (|a - c| ^ 2 * (1 / (2 * N))) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hEG) (Real.sqrt_nonneg _)
    _ = _ := by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
      have he : (m / (N * (N + 2 * m))) * (1 / (2 * N)) =
          (1 / (2 * N)) ^ 2 * (2 * m / (N + 2 * m)) := by
        have : 0 < N + 2 * m := by linarith
        field_simp
      calc
        _ = |a - c| * Real.sqrt ((m / (N * (N + 2 * m))) * (1 / (2 * N))) := by
          rw [Real.sqrt_mul (by positivity)]
          ring
        _ = _ := by
          rw [he, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          ring

/-- The zero-extended Cauchy operators with input `Ioi N` and output `Ioo 0 m` are
trace class for every real regularizer. Their difference satisfies a full trace-norm bound. -/
theorem cauchy_corner_tail_regularizer_trace_norm (a c m N : ℝ) (hm : 0 ≤ m) (hN : 0 < N) :
    ∃ (hA : MemLp (tailK(a, m, N)) 2 volPair) (hC : MemLp (tailK(c, m, N)) 2 volPair)
      (_ : IsTraceClass (integralKernelOp vol (tailK(a, m, N)) hA))
      (_ : IsTraceClass (integralKernelOp vol (tailK(c, m, N)) hC))
      (hD : IsTraceClass (integralKernelOp vol (tailK(a, m, N)) hA -
        integralKernelOp vol (tailK(c, m, N)) hC)),
      traceNorm (integralKernelOp vol (tailK(a, m, N)) hA -
        integralKernelOp vol (tailK(c, m, N)) hC) hD ≤
          |a - c| / (2 * N) * Real.sqrt (2 * m / (N + 2 * m)) := by
  have hA := kernel_memLp a m hN
  have hC := kernel_memLp c m hN
  obtain ⟨hOne, hTOne, _⟩ :=
    cauchy_corner_tail_trace 1 m N (Ioi N) zero_lt_one hm hN.le measurableSet_Ioi Subset.rfl
  have individual (r : ℝ) (hr : MemLp (tailK(r, m, N)) 2 volPair) :
      IsTraceClass (integralKernelOp vol (tailK(r, m, N)) hr) := by
    obtain ⟨hD, _⟩ := difference_bound r 1 hm hN hr hOne
    simpa only [sub_add_cancel] using isTraceClass_add hD hTOne
  obtain ⟨hD, hbound⟩ := difference_bound a c hm hN hA hC
  exact ⟨hA, hC, individual a hA, individual c hC, hD, hbound⟩

end D5.S3.Analytic.Fourier.CauchyCornerTailContinuity
