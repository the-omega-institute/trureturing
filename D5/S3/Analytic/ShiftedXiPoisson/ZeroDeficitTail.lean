/- GID: D5/S3/Analytic/ShiftedXiPoisson/ZeroDeficitTail
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/ZeroDeficitTail
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform comparison of Poisson deficit products with finite truncations. -/

import D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy
import D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitOverlap
import D5.S3.Factorization.JordanCototientRecordLimitInfinity

/-! Weighted product truncation with a summable bound on the individual losses. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitTail

open MeasureTheory Filter Set ProbabilityTheory
open D5.S3.Analytic.ShiftedXiPoisson.ActualShiftedXiEnergy (multipliable_of_unit_interval)
open D5.S3.Analytic.ShiftedXiPoisson.HalfPlanePoissonEnergy (cauchy_boundary_mean)
open D5.S3.Analytic.ShiftedXiPoisson.SingleZeroDeficit (deficit)
open D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitOverlap (deficit_le_cauchy)
open D5.S3.Factorization.JordanCototientRecordLimitInfinity (one_sub_prod_le_sum)
open scoped NNReal Topology

private theorem finite_product_gap (f : ℕ → ℝ) (hf₀ : ∀ i, 0 ≤ f i) (hf₁ : ∀ i, f i ≤ 1)
    {F G : Finset ℕ} (hFG : F ⊆ G) :
    (∏ i ∈ F, f i) - (∏ i ∈ G, f i) ≤ ∑ i ∈ G \ F, (1 - f i) := by
  have hF₁ : ∏ i ∈ F, f i ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => hf₀ i) (fun i _ => hf₁ i)
  have htail : 0 ≤ 1 - ∏ i ∈ G \ F, f i :=
    sub_nonneg.mpr (Finset.prod_le_one₀ (fun i _ => hf₀ i) (fun i _ => hf₁ i))
  calc
    _ = (1 - ∏ i ∈ G \ F, f i) * ∏ i ∈ F, f i := by
      rw [← Finset.prod_sdiff hFG]
      ring
    _ ≤ 1 - ∏ i ∈ G \ F, f i := mul_le_of_le_one_right htail hF₁
    _ ≤ _ := by
      simpa only [sub_sub_cancel] using
        one_sub_prod_le_sum (G \ F) (fun i => 1 - f i)
          (fun i _ => sub_nonneg.mpr (hf₁ i)) (fun i _ => sub_le_self 1 (hf₀ i))

private theorem integrated_product_gap (μ : Measure ℝ) [IsFiniteMeasure μ]
    (F : Finset ℕ) (f : ℕ → ℝ → ℝ) (hf : ∀ i, Measurable (f i))
    (hf₀ : ∀ i t, 0 ≤ f i t) (hf₁ : ∀ i t, f i t ≤ 1)
    (mass : ℕ → ℝ) (hm₀ : ∀ i, 0 ≤ mass i) (hm : Summable mass)
    (hmajor : ∀ i, (∫ t, (1 - f i t) ∂μ) ≤ mass i) :
    let gap := fun t : ℝ => (∏ i ∈ F, f i t) - ∏' i, f i t
    Integrable gap μ ∧ 0 ≤ (∫ t, gap t ∂μ) ∧
      (∫ t, gap t ∂μ) ≤ ∑' i : ↑(F : Set ℕ)ᶜ, mass i := by
  let keep (n : ℕ) := F ∪ Finset.range n
  let partialProduct (G : Finset ℕ) (t : ℝ) := ∏ i ∈ G, f i t
  let full (t : ℝ) := ∏' i, f i t
  let gap (t : ℝ) := partialProduct F t - full t
  let step (n : ℕ) (t : ℝ) := partialProduct F t - partialProduct (keep n) t
  have hkeepMono : Monotone keep := by
    intro n k h i hi
    exact Finset.mem_union.mpr
      ((Finset.mem_union.mp hi).imp id (fun hw => Finset.range_mono h hw))
  have hkeep : Tendsto keep atTop atTop := hkeepMono.tendsto_atTop_finset fun i =>
    ⟨i + 1, Finset.mem_union_right F (Finset.mem_range.mpr (Nat.lt_succ_self i))⟩
  have hfull (t : ℝ) : Tendsto (fun n => partialProduct (keep n) t) atTop (𝓝 (full t)) :=
    (multipliable_of_unit_interval (fun i => hf₀ i t) (fun i => hf₁ i t)).hasProd.comp hkeep
  have hstep (t : ℝ) : Tendsto (fun n => step n t) atTop (𝓝 (gap t)) :=
    tendsto_const_nhds.sub (hfull t)
  have hpartialM (G : Finset ℕ) : Measurable (partialProduct G) :=
    G.measurable_prod (fun i _ => hf i)
  have hstepM (n : ℕ) : Measurable (step n) := (hpartialM F).sub (hpartialM (keep n))
  have hgapM : Measurable gap :=
    measurable_of_tendsto_metrizable hstepM (tendsto_pi_nhds.mpr hstep)
  have hpart₀ (G : Finset ℕ) (t : ℝ) : 0 ≤ partialProduct G t :=
    Finset.prod_nonneg (fun i _ => hf₀ i t)
  have hpart₁ (G : Finset ℕ) (t : ℝ) : partialProduct G t ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ => hf₀ i t) (fun i _ => hf₁ i t)
  have hstep₀ (n : ℕ) (t : ℝ) : 0 ≤ step n t :=
    sub_nonneg.mpr (Finset.prod_le_prod_of_subset_of_le_one₀
      Finset.subset_union_left (fun i _ => hf₀ i t) (fun i _ _ => hf₁ i t))
  have hgap₀ (t : ℝ) : 0 ≤ gap t :=
    ge_of_tendsto (hstep t) (Eventually.of_forall fun n => hstep₀ n t)
  have hgap₁ (t : ℝ) : gap t ≤ 1 :=
    (sub_le_self _ (tprod_nonneg (fun i => hf₀ i t))).trans (hpart₁ F t)
  have hstep₁ (n : ℕ) (t : ℝ) : step n t ≤ 1 :=
    (sub_le_self _ (hpart₀ (keep n) t)).trans (hpart₁ F t)
  have hconst : Integrable (fun _ : ℝ => (1 : ℝ)) μ := integrable_const _
  have hgapI : Integrable gap μ :=
    hconst.mono' hgapM.aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (hgap₀ t)]
      exact hgap₁ t)
  have hstepI (n : ℕ) : Integrable (step n) μ :=
    hconst.mono' (hstepM n).aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (hstep₀ n t)]
      exact hstep₁ n t)
  have hlossI (i : ℕ) : Integrable (fun t => 1 - f i t) μ :=
    hconst.mono' (measurable_const.sub (hf i)).aestronglyMeasurable (ae_of_all _ fun t => by
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hf₁ i t))]
      exact sub_le_self 1 (hf₀ i t))
  have hlimit : Tendsto (fun n => ∫ t, step n t ∂μ) atTop (𝓝 (∫ t, gap t ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ : ℝ => 1)
      (fun n => (hstepM n).aestronglyMeasurable) hconst
      (fun n => ae_of_all _ fun t => by
        rw [Real.norm_of_nonneg (hstep₀ n t)]
        exact hstep₁ n t) (ae_of_all _ hstep)
  refine ⟨hgapI, integral_nonneg hgap₀, le_of_tendsto hlimit (Eventually.of_forall fun n => ?_)⟩
  let omitted := (keep n \ F).subtype (· ∈ (F : Set ℕ)ᶜ)
  calc
    (∫ t, step n t ∂μ) ≤ ∫ t, ∑ i ∈ keep n \ F, (1 - f i t) ∂μ :=
      integral_mono (hstepI n) (integrable_finsetSum _ fun i _ => hlossI i)
        (fun t => finite_product_gap (fun i => f i t) (fun i => hf₀ i t) (fun i => hf₁ i t)
          Finset.subset_union_left)
    _ = ∑ i ∈ keep n \ F, ∫ t, (1 - f i t) ∂μ :=
      integral_finsetSum _ (fun i _ => hlossI i)
    _ ≤ ∑ i ∈ keep n \ F, mass i := Finset.sum_le_sum (fun i _ => hmajor i)
    _ = ∑ i ∈ omitted, mass i := by
      exact (Finset.sum_subtype_of_mem mass (fun i hi => (Finset.mem_sdiff.mp hi).2)).symm
    _ ≤ ∑' i : ↑(F : Set ℕ)ᶜ, mass i :=
      (hm.subtype _).sum_le_tsum omitted (fun i _ => hm₀ i)

private theorem cauchy_average {a h : ℝ≥0} (ha : 0 < a) (hh : 0 < h) (γ : ℝ) :
    Integrable (cauchyPDFReal γ h) (cauchyMeasure 0 a) ∧
    (∫ t : ℝ, cauchyPDFReal γ h t ∂cauchyMeasure 0 a) = cauchyPDFReal 0 (a + h) γ := by
  let denominator (z : ℂ) := ((h : ℝ) : ℂ) - (z - (γ : ℂ)) * Complex.I
  let resolvent (z : ℂ) := ((h : ℝ) : ℂ) / denominator z
  let scale := Real.pi⁻¹ * (h : ℝ)⁻¹
  have ha' : (0 : ℝ) < a := ha
  have hh' : (0 : ℝ) < h := hh
  have hre (z : ℂ) : (denominator z).re = (h : ℝ) + z.im := by
    simp [denominator, Complex.sub_re, Complex.sub_im, Complex.mul_re]
  have him (z : ℂ) : (denominator z).im = -(z.re - γ) := by
    simp [denominator, Complex.sub_re, Complex.sub_im, Complex.mul_im]
  have hnorm (z : ℂ) (hz : 0 ≤ z.im) : (h : ℝ) ≤ ‖denominator z‖ :=
    (le_add_of_nonneg_right hz).trans (hre z ▸ Complex.re_le_norm (denominator z))
  have hden (z : ℂ) (hz : 0 ≤ z.im) : denominator z ≠ 0 := by
    exact norm_pos_iff.mp (hh'.trans_le (hnorm z hz))
  have hdiff : Differentiable ℂ denominator := by
    unfold denominator
    fun_prop
  have hF : DifferentiableOn ℂ resolvent {z | 0 < z.im} := by
    have hc : Differentiable ℂ (fun _ : ℂ => ((h : ℝ) : ℂ)) := differentiable_const _
    exact hc.differentiableOn.div hdiff.differentiableOn (fun z hz => hden z hz.le)
  have hcont : ContinuousOn resolvent {z | 0 ≤ z.im} :=
    continuousOn_const.div hdiff.continuous.continuousOn hden
  have hbounded (z : ℂ) (hz : 0 ≤ z.im) : ‖resolvent z‖ ≤ 1 := by
    unfold resolvent
    rw [norm_div, Complex.norm_of_nonneg h.coe_nonneg]
    exact (div_le_one (hh'.trans_le (hnorm z hz))).mpr (hnorm z hz)
  have hFRe (z : ℂ) : (resolvent z).re =
      (h : ℝ) * ((h : ℝ) + z.im) / ((z.re - γ) ^ 2 + ((h : ℝ) + z.im) ^ 2) := by
    simp only [resolvent, Complex.div_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_apply, hre, him, zero_mul]
    ring
  have hboundary (t : ℝ) : cauchyPDFReal γ h t = scale * (resolvent (t : ℂ)).re := by
    rw [hFRe, cauchyPDFReal_def]
    simp only [Complex.ofReal_re, Complex.ofReal_im, add_zero, scale]
    have hnorm_sq : 0 < (t - γ) ^ 2 + (h : ℝ) ^ 2 := by positivity
    field_simp [hh'.ne', hnorm_sq.ne']
  have hcenter : scale * (resolvent (Complex.I * (a : ℝ))).re =
      cauchyPDFReal 0 (a + h) γ := by
    rw [hFRe, cauchyPDFReal_def]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, mul_zero, one_mul, zero_sub, zero_add, sub_zero, neg_sq,
      NNReal.coe_add, scale, add_comm (h : ℝ) (a : ℝ)]
    have hnorm_sq : 0 < γ ^ 2 + ((a : ℝ) + (h : ℝ)) ^ 2 := by positivity
    field_simp [hh'.ne', hnorm_sq.ne']
  have hcontReal : Continuous (fun t : ℝ => resolvent (t : ℂ)) :=
    hcont.comp_continuous Complex.continuous_ofReal (fun t => by simp)
  have hInt : Integrable (fun t : ℝ => resolvent (t : ℂ)) (cauchyMeasure 0 a) :=
    (integrable_const (1 : ℝ)).mono' hcontReal.aestronglyMeasurable
      (ae_of_all _ fun t => hbounded _ (by simp))
  have hIntRe : Integrable (fun t : ℝ => (resolvent (t : ℂ)).re) (cauchyMeasure 0 a) :=
    Complex.reCLM.integrable_comp hInt
  refine ⟨(hIntRe.const_mul scale).congr (ae_of_all _ fun t => (hboundary t).symm), ?_⟩
  have hmean := congrArg Complex.re (cauchy_boundary_mean a ha hF hcont hbounded)
  rw [← RCLike.re_eq_complex_re, ← integral_re hInt] at hmean
  simp only [RCLike.re_eq_complex_re] at hmean
  simp_rw [hboundary]
  rw [integral_const_mul, hmean, hcenter]

private theorem cauchy_width_le {a h : ℝ≥0} (ha : 0 < a) (γ : ℝ) :
    cauchyPDFReal 0 (a + h) γ ≤ (1 + (h : ℝ) / a) * cauchyPDFReal 0 a γ := by
  have ha' : (0 : ℝ) < a := ha
  have hden : 0 < γ ^ 2 + (a : ℝ) ^ 2 := by positivity
  have hden' : γ ^ 2 + (a : ℝ) ^ 2 ≤ γ ^ 2 + ((a : ℝ) + (h : ℝ)) ^ 2 := by
    gcongr
    exact le_add_of_nonneg_right h.coe_nonneg
  rw [cauchyPDFReal_def, cauchyPDFReal_def, NNReal.coe_add, sub_zero]
  calc
    _ ≤ Real.pi⁻¹ * ((a : ℝ) + h) * (γ ^ 2 + (a : ℝ) ^ 2)⁻¹ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ hden hden') (by positivity)
    _ = _ := by
      field_simp [ha'.ne', hden.ne']

/-- The normalized truncation error of a countable Poisson deficit product is
bounded by the omitted weighted depth mass. Centers may repeat. -/
theorem poisson_deficit_tail {a h : ℝ≥0} (ha : 0 < a) (hh : 0 < h)
    (γ : ℕ → ℝ) (m : ℕ → ℕ) (r : ℕ → ℝ) (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    (hs : Summable (fun i => (m i : ℝ) * cauchyPDFReal 0 a (γ i))) (F : Finset ℕ) :
    let factor (i : ℕ) (t : ℝ) := 1 - deficit (m i) (r i) ((t - γ i) / h)
    let gap t := (∏ i ∈ F, factor i t) - ∏' i, factor i t
    Integrable gap (cauchyMeasure 0 a) ∧
      0 ≤ (h : ℝ)⁻¹ * (∫ t, gap t ∂cauchyMeasure 0 a) ∧
      (h : ℝ)⁻¹ * (∫ t, gap t ∂cauchyMeasure 0 a) ≤
        Real.pi * (1 + (h : ℝ) / a) *
          ∑' i : ↑(F : Set ℕ)ᶜ, (m i : ℝ) * r i * cauchyPDFReal 0 a (γ i) := by
  let μ := cauchyMeasure 0 a
  let factor (i : ℕ) (t : ℝ) := 1 - deficit (m i) (r i) ((t - γ i) / h)
  let mass (i : ℕ) := (m i : ℝ) * r i * cauchyPDFReal 0 a (γ i)
  let multiplier := Real.pi * (1 + (h : ℝ) / a)
  let budget (i : ℕ) := ((h : ℝ) * multiplier) * mass i
  have ha' : (0 : ℝ) < a := ha
  have hh' : (0 : ℝ) < h := hh
  have hf (i : ℕ) : Measurable (factor i) := by
    unfold factor deficit
    fun_prop
  have hf₀ (i : ℕ) (t : ℝ) : 0 ≤ factor i t := by
    have hden : 0 < 1 + ((t - γ i) / (h : ℝ)) ^ 2 := by positivity
    have hdepth : r i ≤ 1 + ((t - γ i) / (h : ℝ)) ^ 2 := by
      linarith [(hr i).2, sq_nonneg ((t - γ i) / (h : ℝ))]
    simp only [factor, deficit, sub_sub_cancel]
    exact pow_nonneg (sub_nonneg.mpr ((div_le_one hden).mpr hdepth)) _
  have hf₁ (i : ℕ) (t : ℝ) : factor i t ≤ 1 :=
    sub_le_self _ (deficit_le_cauchy hh (γ i) t (m i) (hr i)).1
  have hm₀ (i : ℕ) : 0 ≤ mass i := by
    dsimp only [mass]
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hr i).1)
      (cauchyPDF_pos 0 ha.ne' _).le
  have hm : Summable mass := Summable.of_nonneg_of_le hm₀ (fun i => by
    dsimp only [mass]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (Nat.cast_nonneg _) (hr i).2)
      (cauchyPDF_pos 0 ha.ne' _).le) hs
  have hmultiplier : 0 ≤ multiplier := by
    dsimp only [multiplier]
    positivity
  have hbudget (i : ℕ) : 0 ≤ budget i :=
    mul_nonneg (mul_nonneg h.coe_nonneg hmultiplier) (hm₀ i)
  have hmajor (i : ℕ) : (∫ t, (1 - factor i t) ∂μ) ≤ budget i := by
    let c := Real.pi * (m i : ℝ) * r i * (h : ℝ)
    have hc : 0 ≤ c := by
      dsimp only [c]
      exact mul_nonneg (mul_nonneg (mul_nonneg Real.pi_pos.le (Nat.cast_nonneg _))
        (hr i).1) h.coe_nonneg
    have hint : Integrable (fun t => 1 - factor i t) μ :=
      (integrable_const (1 : ℝ)).mono' (measurable_const.sub (hf i)).aestronglyMeasurable
        (ae_of_all _ fun t => by
          rw [Real.norm_of_nonneg (sub_nonneg.mpr (hf₁ i t))]
          exact sub_le_self 1 (hf₀ i t))
    have hpointwise (t : ℝ) : 1 - factor i t ≤ c * cauchyPDFReal (γ i) h t := by
      simp only [factor, sub_sub_cancel]
      exact (deficit_le_cauchy hh (γ i) t (m i) (hr i)).2
    have havg := cauchy_average ha hh (γ i)
    calc
      _ ≤ ∫ t, c * cauchyPDFReal (γ i) h t ∂μ :=
        integral_mono hint (havg.1.const_mul c) hpointwise
      _ = c * cauchyPDFReal 0 (a + h) (γ i) := by
        rw [integral_const_mul, havg.2]
      _ ≤ c * ((1 + (h : ℝ) / a) * cauchyPDFReal 0 a (γ i)) :=
        mul_le_mul_of_nonneg_left (cauchy_width_le ha _) hc
      _ = budget i := by
        dsimp only [c, budget, multiplier, mass]
        ring
  have hgap := integrated_product_gap μ F factor hf hf₀ hf₁ budget hbudget
    (hm.mul_left ((h : ℝ) * multiplier)) hmajor
  refine ⟨hgap.1, mul_nonneg (inv_nonneg.mpr h.coe_nonneg) hgap.2.1, ?_⟩
  refine (mul_le_mul_of_nonneg_left hgap.2.2 (inv_nonneg.mpr h.coe_nonneg)).trans_eq ?_
  change (h : ℝ)⁻¹ * (∑' i : ↑(F : Set ℕ)ᶜ, ((h : ℝ) * multiplier) * mass i) =
    multiplier * ∑' i : ↑(F : Set ℕ)ᶜ, mass i
  rw [tsum_mul_left, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hh'.ne', one_mul]

end D5.S3.Analytic.ShiftedXiPoisson.ZeroDeficitTail
