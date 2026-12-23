/- GID: D5/S3/Analytic/Fourier/CauchyCornerSquare
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerSquare
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive shifted Carleman square and its exact trace norm. -/

import D5.S3.Analytic.Fourier.CauchyCornerTrace
import D5.S3.Quantum.Analysis.TraceClass.LogRegularization

/-! # The positive comparator for a Cauchy corner square -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity HilbertSchmidt
open scoped ENNReal ComplexConjugate
open D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem

namespace D5.S3.Analytic.Fourier.CauchyCornerSquare

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)

/-- The shifted Carleman kernel on the open square, extended by zero on the line. -/
def carlemanKernel (a m : ℝ) : ℝ × ℝ → ℂ :=
  (Ioo 0 m ×ˢ Ioo 0 m).indicator fun p => ((a + p.1 + p.2 : ℝ) : ℂ)⁻¹

private def laplaceFeature (a m : ℝ) : ℝ × ℝ → ℂ :=
  (Ioi 0 ×ˢ Ioo 0 m).indicator fun p => (Real.exp (-(a / 2 + p.2) * p.1) : ℂ)

private theorem laplaceFeature_measurable (a m : ℝ) : Measurable (laplaceFeature a m) := by
  apply Measurable.indicator _ (measurableSet_Ioi.prod measurableSet_Ioo)
  fun_prop

private theorem exp_ray_integral {b : ℝ} (hb : 0 < b) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-b * t) = b⁻¹ := by
  rw [integral_exp_mul_Ioi (neg_lt_zero.mpr hb)]
  simp [div_eq_mul_inv]

private theorem laplaceFeature_section {a m : ℝ} (ha : 0 < a) (x : ℝ) :
    Integrable (fun t => ‖laplaceFeature a m (t, x)‖ ^ 2) vol ∧
      (∫ t, ‖laplaceFeature a m (t, x)‖ ^ 2) =
        (Ioo 0 m).indicator (fun u => (a + 2 * u)⁻¹) x := by
  by_cases hx : x ∈ Ioo 0 m
  · have hb : 0 < a + 2 * x := by linarith [hx.1]
    have he (t : ℝ) : ‖laplaceFeature a m (t, x)‖ ^ 2 =
        (Ioi 0).indicator (fun s => Real.exp (-(a + 2 * x) * s)) t := by
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · simp only [laplaceFeature, indicator_of_mem (show (t, x) ∈ Ioi 0 ×ˢ Ioo 0 m from ⟨ht, hx⟩),
          indicator_of_mem ht, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (Real.exp_pos _), ← Real.exp_nat_mul]
        congr 1
        push_cast
        ring
      · simp [laplaceFeature, ht]
    simp_rw [he]
    exact ⟨(integrable_indicator_iff measurableSet_Ioi).2
      (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hb) 0),
      by rw [integral_indicator measurableSet_Ioi, indicator_of_mem hx, exp_ray_integral hb]⟩
  · simp [laplaceFeature, hx]

private theorem laplaceFeature_integrable {a m : ℝ} (ha : 0 < a) :
    Integrable (fun p => ‖laplaceFeature a m p‖ ^ 2) volPair := by
  refine (integrable_prod_iff'
    ((laplaceFeature_measurable a m).norm.pow_const 2).aestronglyMeasurable).2
    ⟨.of_forall fun x => (laplaceFeature_section ha x).1, ?_⟩
  simp_rw [Real.norm_of_nonneg (sq_nonneg _), (laplaceFeature_section ha _).2]
  apply (integrable_indicator_iff measurableSet_Ioo).2
  have hc : ContinuousOn (fun x : ℝ => (a + 2 * x)⁻¹) (Icc 0 m) := by
    refine (by fun_prop : Continuous (fun x : ℝ => a + 2 * x)).continuousOn.inv₀ ?_
    intro x hx
    exact ne_of_gt (by linarith [hx.1])
  exact hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self

private theorem laplaceFeature_energy {a m : ℝ} (ha : 0 < a) (hm : 0 ≤ m) :
    (∫ p, ‖laplaceFeature a m p‖ ^ 2 ∂volPair) = 1 / 2 * Real.log (1 + 2 * m / a) := by
  rw [integral_prod_symm _ (laplaceFeature_integrable ha)]
  simp_rw [(laplaceFeature_section ha _).2]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hm]
  simp_rw [add_comm a]
  rw [intervalIntegral.integral_comp_mul_add (fun x : ℝ => x⁻¹) (by norm_num : (2 : ℝ) ≠ 0)]
  simp only [mul_zero, zero_add, smul_eq_mul, one_div]
  rw [integral_inv_of_pos ha (by linarith)]
  congr 2
  field_simp
  ring

private theorem carleman_memLp {a m : ℝ} (ha : 0 < a) :
    MemLp (carlemanKernel a m) 2 volPair := by
  let S := Ioo (0 : ℝ) m ×ˢ Ioo 0 m
  have hs : MeasurableSet S := measurableSet_Ioo.prod measurableSet_Ioo
  have hmeas : Measurable (carlemanKernel a m) := by
    apply Measurable.indicator _ hs
    fun_prop
  have hb : Integrable (S.indicator (fun _ => a⁻¹ ^ 2)) volPair := by
    apply (integrable_indicator_iff hs).2
    apply integrableOn_const
    · rw [show S = Ioo (0 : ℝ) m ×ˢ Ioo 0 m from rfl, Measure.prod_prod]
      simp [Real.volume_Ioo, ENNReal.mul_ne_top]
    · exact enorm_ne_top
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  refine hb.mono' (hmeas.norm.pow_const 2).aestronglyMeasurable (.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  change _ ≤ (Ioo 0 m ×ˢ Ioo 0 m).indicator (fun _ => a⁻¹ ^ 2) p
  by_cases hp : p ∈ Ioo 0 m ×ˢ Ioo 0 m
  · have ha' : a ≤ a + p.1 + p.2 := by linarith [hp.1.1, hp.2.1]
    simp only [carlemanKernel, indicator_of_mem hp, norm_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (ha.trans_le ha')]
    exact pow_le_pow_left₀ (inv_nonneg.mpr (ha.trans_le ha').le) (inv_anti₀ ha ha') 2
  · simp only [carlemanKernel, indicator_of_notMem hp, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), le_refl]

private theorem carleman_gram_kernel {a m : ℝ} (ha : 0 < a) (p : ℝ × ℝ) :
    carlemanKernel a m p =
      ∫ t, conj (laplaceFeature a m (t, p.1)) * laplaceFeature a m (t, p.2) := by
  by_cases hx : p.1 ∈ Ioo 0 m
  · by_cases hy : p.2 ∈ Ioo 0 m
    · have hb : 0 < a + p.1 + p.2 := by linarith [hx.1, hy.1]
      have he (t : ℝ) : conj (laplaceFeature a m (t, p.1)) * laplaceFeature a m (t, p.2) =
          (Ioi 0).indicator (fun s => (Real.exp (-(a + p.1 + p.2) * s) : ℂ)) t := by
        by_cases ht : t ∈ Ioi (0 : ℝ)
        · have htx : (t, p.1) ∈ Ioi 0 ×ˢ Ioo 0 m := ⟨ht, hx⟩
          have hty : (t, p.2) ∈ Ioi 0 ×ˢ Ioo 0 m := ⟨ht, hy⟩
          simp only [laplaceFeature, indicator_of_mem htx, indicator_of_mem hty,
            indicator_of_mem ht,
            Complex.conj_ofReal, ← Complex.ofReal_mul, ← Real.exp_add]
          congr 2
          ring
        · simp [laplaceFeature, ht]
      simp_rw [he]
      rw [carlemanKernel, indicator_of_mem (show p ∈ Ioo 0 m ×ˢ Ioo 0 m from ⟨hx, hy⟩),
        integral_indicator measurableSet_Ioi, integral_complex_ofReal, exp_ray_integral hb]
      norm_cast
    · simp [carlemanKernel, laplaceFeature, indicator_apply, hy]
  · simp [carlemanKernel, laplaceFeature, indicator_apply, hx]

/-- The shifted Carleman square on complex Lebesgue L² is positive and trace class.
Its full trace norm is half the logarithm of one plus twice the length divided by the shift. -/
theorem carleman_square_trace (a m : ℝ) (ha : 0 < a) (hm : 0 ≤ m) :
    ∃ (hK : MemLp (carlemanKernel a m) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (carlemanKernel a m) hK)),
      0 ≤ integralKernelOp vol (carlemanKernel a m) hK ∧
        traceNorm (integralKernelOp vol (carlemanKernel a m) hK) hT =
          1 / 2 * Real.log (1 + 2 * m / a) := by
  let F := laplaceFeature a m
  have hF : MemLp F 2 volPair :=
    (memLp_two_iff_integrable_sq_norm (laplaceFeature_measurable a m).aestronglyMeasurable).2
      (laplaceFeature_integrable ha)
  let A := integralKernelOp vol F hF
  have hK : MemLp (carlemanKernel a m) 2 volPair := carleman_memLp ha
  have hkernel : carlemanKernel a m = fun p => ∫ t, conj (F (t, p.1)) * F (t, p.2) :=
    funext (carleman_gram_kernel ha)
  have hGram : integralKernelOp vol (carlemanKernel a m) hK = star A * A := by
    revert hK
    rw [hkernel]
    exact integralKernelOp_gram vol F hF
  have hT := isTraceClass_star_mul_self_of_isHilbertSchmidt
    (integralKernelOp_hilbertSchmidt vol F hF)
  have hpos : 0 ≤ star A * A := star_mul_self_nonneg A
  refine ⟨hK, hGram ▸ hT, hGram ▸ hpos, ?_⟩
  let Line := Lp ℂ 2 vol
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology Line := Lp.SecondCountableTopology
  obtain ⟨w, b, hb⟩ := exists_hilbertBasis ℂ Line
  let : Countable w := (CountableBasisPort.countable_of_orthonormal (hb ▸ b.orthonormal)).to_subtype
  calc
    _ = traceNorm (star A * A) hT := by congr 1
    _ = (trace (star A * A) hT).re := QuantumLogEnergy.traceNorm_eq_re_trace hT hpos
    _ = _ := by
      have ht := integralKernelOp_trace_star_mul vol b F hF
      change trace (star A * A) hT = _ at ht
      rw [ht, Complex.ofReal_re]
      exact laplaceFeature_energy ha hm

end D5.S3.Analytic.Fourier.CauchyCornerSquare
