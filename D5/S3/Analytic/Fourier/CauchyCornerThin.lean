/- GID: D5/S3/Analytic/Fourier/CauchyCornerThin
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCornerThin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform leading trace-norm estimate for a normalized thin Cauchy corner. -/

import D5.S3.Analytic.Fourier.CauchyCornerTail
import D5.S3.Quantum.Analysis.Hankel.TraceClassSeries

/-! # Leading trace norm of a thin Cauchy corner -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity HilbertSchmidt InnerProductSpace
open scoped ENNReal InnerProductSpace
open D5.S3.Analytic.Fourier.CauchyCornerTrace (denom denom_re)
open D5.S3.Analytic.Fourier.CauchyCornerTail
open D5.S3.Quantum.Analysis.Hankel (rankOneTrace rankOneTrace_norm)

namespace D5.S3.Analytic.Fourier.CauchyCornerThin

local notation "vol" => (volume : Measure ℝ)
local notation "volPair" => (Measure.prod vol vol)
local notation "Line" => (Lp ℂ 2 vol)

private def rowConstant (r : ℝ) : ℝ → ℂ := (Ioo 0 r).indicator fun _ => 1
private def rowCoordinate (r : ℝ) : ℝ → ℂ :=
  (Ioo 0 r).indicator fun x => Complex.I * (x : ℂ)
private def inputFactor (J : Set ℝ) : ℝ → ℂ :=
  J.indicator fun y => (denom 1 0 y)⁻¹

private theorem rowConstant_sq (r x : ℝ) :
    ‖rowConstant r x‖ ^ 2 = (Ioo 0 r).indicator (fun _ => (1 : ℝ)) x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) r <;> simp [rowConstant, hx]

private theorem rowCoordinate_sq (r x : ℝ) :
    ‖rowCoordinate r x‖ ^ 2 = (Ioo 0 r).indicator (fun x : ℝ => x ^ 2) x := by
  by_cases hx : x ∈ Ioo (0 : ℝ) r <;> simp [rowCoordinate, hx, sq_abs]

private theorem inputFactor_sq (J : Set ℝ) (y : ℝ) :
    ‖inputFactor J y‖ ^ 2 = J.indicator (fun y : ℝ => (1 + y ^ 2)⁻¹) y := by
  by_cases hy : y ∈ J
  · rw [inputFactor, indicator_of_mem hy, indicator_of_mem hy, norm_inv, inv_pow,
      Complex.sq_norm, Complex.normSq_apply]
    simp [denom, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, pow_two]
  · simp [inputFactor, hy]

private theorem norm_sq_toLp {f : ℝ → ℂ} (hf : MemLp f 2 vol) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 := by
  rw [KernelSections.lp_norm_sq_integral vol]
  exact integral_congr_ae (hf.coeFn_toLp.fun_comp (fun z => ‖z‖ ^ 2))

private theorem rowConstant_norm {r : ℝ} (hr : 0 ≤ r) :
    ∃ h : MemLp (rowConstant r) 2 vol, ‖h.toLp (rowConstant r)‖ = Real.sqrt r := by
  have hm : Measurable (rowConstant r) := measurable_const.indicator measurableSet_Ioo
  have h : MemLp (rowConstant r) 2 vol := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    simp_rw [rowConstant_sq]
    exact (integrable_indicator_iff measurableSet_Ioo).2
      (integrableOn_const (by simp [Real.volume_Ioo]))
  refine ⟨h, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp h]
  simp_rw [rowConstant_sq]
  rw [integral_indicator measurableSet_Ioo]
  simp [hr]

private theorem rowCoordinate_norm {r : ℝ} (hr : 0 ≤ r) :
    ∃ h : MemLp (rowCoordinate r) 2 vol,
      ‖h.toLp (rowCoordinate r)‖ = Real.sqrt (r ^ 3 / 3) := by
  have hm : Measurable (rowCoordinate r) := by
    apply Measurable.indicator _ measurableSet_Ioo
    fun_prop
  have hi : IntervalIntegrable (fun x : ℝ => x ^ 2) vol 0 r :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have h : MemLp (rowCoordinate r) 2 vol := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    simp_rw [rowCoordinate_sq]
    exact (integrable_indicator_iff measurableSet_Ioo).2
      (hi.1.mono_set Ioo_subset_Ioc_self)
  refine ⟨h, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_toLp h]
  simp_rw [rowCoordinate_sq]
  rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hr, integral_pow]
  norm_num

private theorem inputFactor_norm {J : Set ℝ} {θ : ℝ} (hJ : MeasurableSet J)
    (hθ : (∫ y in J, (1 + y ^ 2)⁻¹) = θ) :
    ∃ h : MemLp (inputFactor J) 2 vol,
      ‖h.star.toLp (star (inputFactor J))‖ = Real.sqrt θ := by
  have hm : Measurable (inputFactor J) := by
    apply Measurable.indicator _ hJ
    unfold denom
    fun_prop
  have h : MemLp (inputFactor J) 2 vol := by
    rw [memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable]
    simp_rw [inputFactor_sq]
    exact integrable_inv_one_add_sq.indicator hJ
  refine ⟨h, ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg _), KernelSections.section_norm vol h]
  simp_rw [inputFactor_sq]
  rw [integral_indicator hJ, hθ]

private theorem multiplier_norm {g : ℝ → ℂ} {c : ℝ} (hc : 0 ≤ c)
    (hg : MemLp g ∞ vol) (hbound : ∀ x, ‖g x‖ ≤ c) :
    ‖mulOp vol g hg‖ ≤ c := by
  apply ContinuousLinearMap.opNorm_le_bound _ hc
  intro f
  calc
    ‖mulOp vol g hg f‖ ≤ ‖(c : ℂ) • f‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [mulOp_ae vol g hg f, Lp.coeFn_smul (c : ℂ) f] with x hx hs
      rw [hx, hs]
      change ‖g x * f x‖ ≤ ‖(c : ℂ) • f x‖
      rw [norm_mul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]
      exact mul_le_mul_of_nonneg_right (hbound x) (norm_nonneg _)
    _ = c * ‖f‖ := by rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hc]

private theorem denom_zero_row_norm (y : ℝ) : 1 ≤ ‖denom 1 0 y‖ := by
  have h := Complex.abs_re_le_norm (denom 1 0 y)
  simpa only [denom_re, abs_one] using h

private theorem rankOneTrace_ae {u v : ℝ → ℂ} (hu : MemLp u 2 vol)
    (hv : MemLp v 2 vol) (f : Line) :
    (rankOneTrace (hu.toLp u) (hv.star.toLp (star v))).1 f =ᵐ[vol]
      fun x => u x * ∫ y, v y * f y := by
  change (rankOne ℂ (hu.toLp u) (hv.star.toLp (star v)) f : ℝ → ℂ) =ᵐ[vol] _
  rw [rankOne_apply, KernelSections.section_inner vol hv]
  filter_upwards [Lp.coeFn_smul (∫ y, v y * f y) (hu.toLp u), hu.coeFn_toLp] with x hx hux
  rw [hx]
  change (∫ y, v y * f y) • (hu.toLp u) x = _
  rw [hux, smul_eq_mul, mul_comm]

private theorem thin_estimate {r θ : ℝ} {J : Set ℝ} (hr : 0 ≤ r) (hr₁ : r < 1)
    (hJ : MeasurableSet J) (hpos : J ⊆ Ioi 0)
    (hvalue : (∫ y in J, (1 + y ^ 2)⁻¹) = θ) :
    ∃ (hK : MemLp (tailKernel 1 r J) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r J) hK)),
      |traceNorm (integralKernelOp vol (tailKernel 1 r J) hK) hT - Real.sqrt (r * θ)| ≤
        Real.sqrt (r * θ) * r / (Real.sqrt 3 * (1 - r)) := by
  obtain ⟨hK, hT, _⟩ := cauchy_corner_tail_trace 1 r 0 J zero_lt_one hr le_rfl hJ hpos
  obtain ⟨hu, hnu⟩ := rowConstant_norm hr
  obtain ⟨hw, hnw⟩ := rowCoordinate_norm hr
  obtain ⟨hv, hnv⟩ := inputFactor_norm hJ hvalue
  let T := integralKernelOp vol (tailKernel 1 r J) hK
  let W := TraceClass.ofOperator T hT
  let L := rankOneTrace (hu.toLp _) (hv.star.toLp _)
  let M := rankOneTrace (hw.toLp _) (hv.star.toLp _)
  let b : ℝ → ℂ := fun y => (denom 1 0 y)⁻¹
  have hb₁ (y : ℝ) : ‖b y‖ ≤ 1 := by
    dsimp [b]
    rw [norm_inv]
    exact inv_le_one_of_one_le₀ (denom_zero_row_norm y)
  have ha₁ (x : ℝ) : ‖rowCoordinate r x‖ ≤ r := by
    by_cases hx : x ∈ Ioo (0 : ℝ) r
    · simpa [rowCoordinate, hx, norm_mul, Complex.norm_real, Real.norm_of_nonneg hx.1.le]
        using hx.2.le
    · simp [rowCoordinate, hx, hr]
  have ha : MemLp (rowCoordinate r) ∞ vol := by
    apply memLp_top_of_bound _ r (.of_forall ha₁)
    apply Measurable.aestronglyMeasurable
    apply Measurable.indicator _ measurableSet_Ioo
    fun_prop
  have hb : MemLp b ∞ vol := by
    apply memLp_top_of_bound _ 1 (.of_forall hb₁)
    apply Measurable.aestronglyMeasurable
    unfold b denom
    fun_prop
  let A := mulOp vol (rowCoordinate r) ha
  let B := mulOp vol b hb
  have hA : ‖A‖ ≤ r := multiplier_norm hr ha ha₁
  have hB : ‖B‖ ≤ 1 := multiplier_norm zero_le_one hb hb₁
  have hAL : A * L.1 = M.1 := by
    ext1 f
    apply Lp.ext
    filter_upwards [mulOp_ae vol (rowCoordinate r) ha (L.1 f),
      rankOneTrace_ae hu hv f, rankOneTrace_ae hw hv f] with x hx hL hM
    change (A (L.1 f)) x = (M.1 f) x
    rw [hx, hL, hM, ← mul_assoc]
    by_cases h : x ∈ Ioo (0 : ℝ) r <;> simp [rowCoordinate, rowConstant, h]
  let weighted : ℝ × ℝ → ℂ := fun p =>
    rowCoordinate r p.1 * tailKernel 1 r J p * b p.2
  obtain ⟨hWeighted, hATB⟩ : ∃ h : MemLp weighted 2 volPair,
      A * T * B = integralKernelOp vol weighted h := by
    change ∃ h : MemLp weighted 2 volPair, A ∘L T ∘L B = integralKernelOp vol weighted h
    exact ⟨_, integralKernelOp_mulOp_both vol _ hK _ _ ha hb⟩
  have hpoint (x y : ℝ) :
      tailKernel 1 r J (x, y) = rowConstant r x * inputFactor J y + weighted (x, y) := by
    by_cases hx : x ∈ Ioo (0 : ℝ) r <;> by_cases hy : y ∈ J
    · have hxy : (x, y) ∈ Ioo 0 r ×ˢ J := ⟨hx, hy⟩
      have hne (u : ℝ) : denom 1 u y ≠ 0 := by
        intro h
        have hd := denom_re 1 u y
        rw [h, Complex.zero_re] at hd
        norm_num at hd
      simp only [weighted, tailKernel, rowConstant, inputFactor, rowCoordinate, b,
        indicator_of_mem hxy, indicator_of_mem hx, indicator_of_mem hy, one_mul]
      field_simp [hne x, hne 0]
      simp [denom]
      ring
    all_goals simp [weighted, tailKernel, rowConstant, inputFactor, rowCoordinate,
      indicator_apply, hx, hy]
  have hTL : T = L.1 + A * T * B := by
    rw [hATB]
    ext1 f
    apply Lp.ext
    filter_upwards [integralKernelOp_ae vol (tailKernel 1 r J) hK f,
      integralKernelOp_ae vol weighted hWeighted f, rankOneTrace_ae hu hv f,
      Lp.coeFn_add (L.1 f) (integralKernelOp vol weighted hWeighted f),
      KernelSections.kernel_section_memLp vol hWeighted] with x hx hweight hL hadd hsection
    change (T f) x = (L.1 f + integralKernelOp vol weighted hWeighted f) x
    rw [hadd, hx]
    change (∫ y, tailKernel 1 r J (x, y) * f y) =
      (L.1 f) x + (integralKernelOp vol weighted hWeighted f) x
    change (L.1 f) x = _ at hL
    rw [hL, hweight, ← integral_const_mul, ← integral_add]
    · apply integral_congr_ae
      refine .of_forall fun y => ?_
      dsimp only
      rw [hpoint, add_mul, mul_assoc]
    · exact (hv.integrable_mul (Lp.memLp f)).const_mul _
    · exact hsection.integrable_mul (Lp.memLp f)
  let D := W - L
  let E := TraceClass.ofOperator (1 * M.1 * B)
    (isTraceClass_mul_mul (TraceClass.isTraceClass_coe M))
  let F := TraceClass.ofOperator (A * D.1 * B)
    (isTraceClass_mul_mul (TraceClass.isTraceClass_coe D))
  have hD : D = E + F := by
    apply Subtype.ext
    change T - L.1 = (1 * M.1 * B) + (A * (T - L.1) * B)
    rw [one_mul, ← hAL, mul_sub, sub_mul]
    calc
      T - L.1 = A * T * B := sub_eq_iff_eq_add'.2 hTL
      _ = A * L.1 * B + (A * T * B - A * L.1 * B) := by abel
  have hE : ‖E‖ ≤ ‖M‖ := by
    rw [TraceClass.norm_eq_traceNorm E]
    calc
      _ ≤ ‖(1 : Line →L[ℂ] Line)‖ * ‖M‖ * ‖B‖ := by
        rw [TraceClass.norm_eq_traceNorm M]
        exact traceNorm_mul_mul_le (TraceClass.isTraceClass_coe M) _
      _ ≤ ‖M‖ := by
        have h₁ : ‖(1 : Line →L[ℂ] Line)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
        simpa only [one_mul, mul_one] using mul_le_mul
          (mul_le_mul_of_nonneg_right h₁ (norm_nonneg M)) hB (norm_nonneg B)
          (by positivity : 0 ≤ (1 : ℝ) * ‖M‖)
  have hF : ‖F‖ ≤ r * ‖D‖ := by
    rw [TraceClass.norm_eq_traceNorm F]
    calc
      _ ≤ ‖A‖ * ‖D‖ * ‖B‖ := by
        rw [TraceClass.norm_eq_traceNorm D]
        exact traceNorm_mul_mul_le (TraceClass.isTraceClass_coe D) _
      _ ≤ r * ‖D‖ := by
        simpa using mul_le_mul (mul_le_mul_of_nonneg_right hA (norm_nonneg D))
          hB (norm_nonneg B) (mul_nonneg hr (norm_nonneg D))
  have hbound : ‖D‖ ≤ ‖M‖ / (1 - r) := by
    apply (le_div_iff₀ (sub_pos.mpr hr₁)).2
    have h := (norm_add_le E F).trans (add_le_add hE hF)
    rw [← hD] at h
    linarith only [h]
  have hLnorm : ‖L‖ = Real.sqrt (r * θ) := by
    dsimp [L]
    rw [rankOneTrace_norm, hnu, hnv, Real.sqrt_mul hr]
  have hMnorm : ‖M‖ = Real.sqrt (r * θ) * r / Real.sqrt 3 := by
    dsimp [M]
    rw [rankOneTrace_norm, hnw, hnv, Real.sqrt_mul hr, Real.sqrt_div (by positivity),
      show r ^ 3 = r * r ^ 2 by ring, Real.sqrt_mul hr, Real.sqrt_sq hr]
    ring
  refine ⟨hK, hT, ?_⟩
  change |‖W‖ - Real.sqrt (r * θ)| ≤ _
  rw [← hLnorm]
  calc
    _ ≤ ‖D‖ := abs_norm_sub_norm_le W L
    _ ≤ _ := hbound
    _ = _ := by rw [hMnorm, div_div, hLnorm]

/-- The normalized Cauchy corner has a uniform leading estimate in the full trace norm.
The absolute estimate includes the empty row and the relative estimate applies to positive widths. -/
theorem cauchy_corner_thin_leading (r : ℝ) (J : Set ℝ) (θ : ℝ)
    (hr : 0 ≤ r) (hr₁ : r < 1)
    (hJ : (∃ s : ℝ, r ≤ s ∧ J = Ioo 0 s ∧ θ = Real.arctan s) ∨
      (J = Ioi 0 ∧ θ = Real.pi / 2)) :
    ∃ (hK : MemLp (tailKernel 1 r J) 2 volPair)
      (hT : IsTraceClass (integralKernelOp vol (tailKernel 1 r J) hK)),
      |traceNorm (integralKernelOp vol (tailKernel 1 r J) hK) hT - Real.sqrt (r * θ)| ≤
        Real.sqrt (r * θ) * r / (Real.sqrt 3 * (1 - r)) ∧
      (0 < r → |traceNorm (integralKernelOp vol (tailKernel 1 r J) hK) hT /
          Real.sqrt (r * θ) - 1| ≤ r / (Real.sqrt 3 * (1 - r))) := by
  have endpoints : MeasurableSet J ∧ J ⊆ Ioi 0 ∧
      (0 < r → 0 < θ) ∧ (∫ y in J, (1 + y ^ 2)⁻¹) = θ := by
    rcases hJ with ⟨s, hrs, rfl, rfl⟩ | ⟨rfl, rfl⟩
    · refine ⟨measurableSet_Ioo, fun _ h => h.1, ?_, ?_⟩
      · exact fun h => Real.arctan_pos.mpr (h.trans_le hrs)
      · rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (hr.trans hrs),
          integral_inv_one_add_sq, Real.arctan_zero, sub_zero]
    · exact ⟨measurableSet_Ioi, Subset.rfl, by intro; positivity,
        by rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]⟩
  obtain ⟨hm, hsub, hθpos, hvalue⟩ := endpoints
  obtain ⟨hK, hT, habs⟩ := thin_estimate hr hr₁ hm hsub hvalue
  refine ⟨hK, hT, habs, fun hp => ?_⟩
  have hroot := Real.sqrt_pos.2 (mul_pos hp (hθpos hp))
  rw [div_sub_one hroot.ne', abs_div, abs_of_pos hroot]
  apply (div_le_iff₀ hroot).2
  rw [mul_comm (r / _), ← mul_div_assoc]
  exact habs

namespace Rows

export CauchyCornerThin (rowConstant rowCoordinate inputFactor rowConstant_norm
  rowCoordinate_norm inputFactor_norm multiplier_norm denom_zero_row_norm rankOneTrace_ae)

end Rows

end D5.S3.Analytic.Fourier.CauchyCornerThin
