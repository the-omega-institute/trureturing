/- GID: D5/S3/Analytic/Fourier/CauchySlabGram
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchySlabGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cauchy slab Gram stability under nonincreasing factor energy. -/

import D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernelLinearity
import D5.S3.Quantum.Analysis.Wigner.IntegralKernelGram
import D5.S3.Quantum.Analysis.TraceClass.IdealNorm
import D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! # Cauchy slab Gram stability -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure Set Filter NullConeGravity HilbertSchmidt
open D5.S3.Quantum.Analysis.NullConeGravity.QuarterPowerSqrtHilbertSchmidt (hsSq)
open scoped ENNReal

namespace D5.S3.Analytic.Fourier.CauchySlabGram

abbrev Line := Lp ℂ 2 (volume : Measure ℝ)

private def denom (a t : ℝ) : ℂ := (a : ℂ) - Complex.I * (t : ℂ)

/-- The unweighted rational Cauchy kernel with full output and zero extension in the input. -/
def slabKernel (a lo hi : ℝ) (p : ℝ × ℝ) : ℂ :=
  (Prod.snd ⁻¹' Icc lo hi).indicator (fun p => (denom a (p.1 - p.2))⁻¹) p

/-- The weighted and deformed rational Cauchy kernel on the same input slab. -/
def deformedKernel (a lo hi : ℝ) (φ j : ℝ → ℝ) (p : ℝ × ℝ) : ℂ :=
  (Prod.snd ⁻¹' Icc lo hi).indicator
    (fun p => (Real.sqrt (j p.1 * j p.2) : ℂ) * (denom a (φ p.1 - φ p.2))⁻¹) p

private theorem denom_ne_zero {a : ℝ} (ha : 0 < a) (t : ℝ) : denom a t ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  simp [denom, Complex.mul_re, ha.ne'] at hre

private theorem weight_error {ε u v : ℝ} (hε : ε ≤ 1)
    (hu : |u - 1| ≤ ε) (hv : |v - 1| ≤ ε) : |Real.sqrt (u * v) - 1| ≤ ε := by
  obtain ⟨hu₀, hu₁⟩ := abs_le.mp hu
  obtain ⟨hv₀, hv₁⟩ := abs_le.mp hv
  have hl : 0 ≤ 1 - ε := by linarith
  have hu' : 1 - ε ≤ u := by linarith
  have hv' : 1 - ε ≤ v := by linarith
  have hlow := mul_le_mul hu' hv' hl (hl.trans hu')
  have hu'' : u ≤ 1 + ε := by linarith
  have hv'' : v ≤ 1 + ε := by linarith
  have hhigh := mul_le_mul hu'' hv'' (hl.trans hv') ((hl.trans hu').trans hu'')
  have hs := Real.sq_sqrt (mul_nonneg (hl.trans hu') (hl.trans hv'))
  have hpos := Real.sqrt_nonneg (u * v)
  have huε : 0 ≤ 1 + ε := (hl.trans hu').trans hu''
  have hLower := (sq_le_sq₀ hl hpos).mp (show (1 - ε) ^ 2 ≤ Real.sqrt (u * v) ^ 2 by
    rw [hs, sq]
    exact hlow)
  have hUpper := (sq_le_sq₀ hpos huε).mp (show Real.sqrt (u * v) ^ 2 ≤ (1 + ε) ^ 2 by
    rw [hs, sq]
    exact hhigh)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private theorem resolvent_error {a ε d e w : ℝ} (ha : 0 < a) (hε : 0 ≤ ε)
    (hε' : ε < 1) (he : |e - d| ≤ ε * |d|) (hw : |w - 1| ≤ ε) :
    ‖(w : ℂ) * (denom a e)⁻¹ - (denom a d)⁻¹‖ ≤
      (2 * ε / (1 - ε)) * ‖(denom a d)⁻¹‖ := by
  have hd : |d| ≤ ‖denom a d‖ := by
    simpa [denom, Complex.sub_im, Complex.mul_im] using Complex.abs_im_le_norm (denom a d)
  have hdiff : ‖denom a d - denom a e‖ ≤ ε * ‖denom a d‖ := by
    rw [show denom a d - denom a e = Complex.I * ((e - d : ℝ) : ℂ) by
      simp only [denom, Complex.ofReal_sub]
      ring, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact he.trans (mul_le_mul_of_nonneg_left hd hε)
  have htriangle : ‖denom a d‖ ≤ ‖denom a d - denom a e‖ + ‖denom a e‖ := by
    simpa only [sub_add_cancel] using norm_add_le (denom a d - denom a e) (denom a e)
  have hl : (1 - ε) * ‖denom a d‖ ≤ ‖denom a e‖ := by linarith
  have hnum : ‖(((w - 1 : ℝ) : ℂ) * denom a d) + (denom a d - denom a e)‖ ≤
      2 * ε * ‖denom a d‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    linarith [mul_le_mul_of_nonneg_right hw (norm_nonneg (denom a d))]
  have hdp : 0 < ‖denom a d‖ := norm_pos_iff.mpr (denom_ne_zero ha d)
  have hep : 0 < ‖denom a e‖ := norm_pos_iff.mpr (denom_ne_zero ha e)
  rw [show (w : ℂ) * (denom a e)⁻¹ - (denom a d)⁻¹ =
      ((((w - 1 : ℝ) : ℂ) * denom a d) + (denom a d - denom a e)) /
        (denom a d * denom a e) by
      push_cast
      field_simp [denom_ne_zero ha d, denom_ne_zero ha e]
      ring,
    norm_div, norm_mul, norm_inv]
  calc
    _ ≤ (2 * ε * ‖denom a d‖) / (‖denom a d‖ * ‖denom a e‖) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    _ = (2 * ε) / ‖denom a e‖ := by field_simp
    _ ≤ (2 * ε) / ((1 - ε) * ‖denom a d‖) :=
      div_le_div_of_nonneg_left (by positivity) (mul_pos (by linarith) hdp) hl
    _ = _ := by rw [div_mul_eq_div_div, div_eq_mul_inv (2 * ε / (1 - ε))]

private theorem slabKernel_memLp {a : ℝ} (ha : 0 < a) (lo hi : ℝ) :
    MemLp (slabKernel a lo hi) 2 ((volume : Measure ℝ).prod volume) := by
  have hm : Measurable (slabKernel a lo hi) := by
    unfold slabKernel denom
    exact (by fun_prop : Measurable _).indicator (measurable_snd measurableSet_Icc)
  apply (memLp_two_iff_integrable_sq_norm hm.aestronglyMeasurable).mpr
  let g : ℝ → ℝ := fun x => (a ^ 2 + x ^ 2)⁻¹
  have hg : Integrable g := by
    have h := (integrable_inv_one_add_mul_sq (inv_ne_zero ha.ne')).const_mul ((a ^ 2)⁻¹)
    refine h.congr (.of_forall fun x => ?_)
    change (a ^ 2)⁻¹ * (1 + (a⁻¹ * x) ^ 2)⁻¹ = (a ^ 2 + x ^ 2)⁻¹
    have hp : 0 < a ^ 2 + x ^ 2 := by positivity
    have hp' : 0 < 1 + (a⁻¹ * x) ^ 2 := by positivity
    field_simp [ha.ne', hp.ne', hp'.ne']
  have hnorm (x : ℝ) : ‖(denom a x)⁻¹‖ ^ 2 = g x := by
    rw [norm_inv, inv_pow, Complex.sq_norm]
    simp [g, denom, Complex.normSq_apply, Complex.mul_re, Complex.mul_im, pow_two]
  refine (integrable_prod_iff' (hm.norm.pow_const 2).aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · exact .of_forall fun y => by
      by_cases hy : y ∈ Icc lo hi
      · simp only [slabKernel, mem_preimage, hy, indicator_of_mem, hnorm]
        exact (measurePreserving_sub_right volume y).integrable_comp_of_integrable hg
      · simp [slabKernel, hy]
  · have hmass (y : ℝ) : (∫ x, ‖‖slabKernel a lo hi (x, y)‖ ^ 2‖) =
        (Icc lo hi).indicator (fun _ => ∫ x, g x) y := by
      by_cases hy : y ∈ Icc lo hi
      · simp only [slabKernel, mem_preimage, hy, indicator_of_mem,
          Real.norm_eq_abs, hnorm]
        simp only [g, abs_of_nonneg (inv_nonneg.mpr (add_nonneg (sq_nonneg a) (sq_nonneg _)))]
        exact (measurePreserving_sub_right volume y).integral_comp
          (MeasurableEquiv.subRight y).measurableEmbedding g
      · simp [slabKernel, hy]
    simp_rw [hmass]
    rw [integrable_indicator_iff measurableSet_Icc]
    exact integrableOn_const (by simp [Real.volume_Icc])

private theorem gram_bound {A B : Line →L[ℂ] Line}
    (hA : IsHilbertSchmidt A) (hB : IsHilbertSchmidt B) :
    ∃ hG : IsTraceClass (star B * B - star A * A),
      traceNorm (star B * B - star A * A) hG ≤
        (Real.sqrt (hsSq B hB) + Real.sqrt (hsSq A hA)) *
          Real.sqrt (hsSq (B - A) (isHilbertSchmidt_sub hB hA)) := by
  let R := B - A
  have hR : IsHilbertSchmidt R := isHilbertSchmidt_sub hB hA
  have h₁ := isTraceClass_mul_of_isHilbertSchmidt (isHilbertSchmidt_star hB) hR
  have h₂ := isTraceClass_mul_of_isHilbertSchmidt (isHilbertSchmidt_star hR) hA
  have heq : star B * B - star A * A = star B * R + star R * A := by
    rw [show star R = star B - star A from star_sub B A, show R = B - A from rfl, mul_sub, sub_mul]
    abel
  have hG : IsTraceClass (star B * B - star A * A) :=
    heq ▸ isTraceClass_add h₁ h₂
  refine ⟨hG, ?_⟩
  let b := (exists_hilbertBasis ℂ Line).choose_spec.choose
  have hstar (S : Line →L[ℂ] Line) (hS : IsHilbertSchmidt S) :
      (∑' i, ‖(star S) (b i)‖ ^ 2) = hsSq S hS := by
    rw [ContinuousLinearMap.star_eq_adjoint]
    exact (hasSum_norm_sq_apply_eq_adjoint b b
      (summable_norm_sq_apply_of_hilbertBasis _ b hS)).tsum_eq
  calc
    _ = traceNorm (star B * R + star R * A) (isTraceClass_add h₁ h₂) := by
      congr 1
    _ ≤ traceNorm (star B * R) h₁ + traceNorm (star R * A) h₂ :=
      traceNorm_add_le h₁ h₂ _
    _ ≤ Real.sqrt (hsSq B hB) * Real.sqrt (hsSq R hR) +
        Real.sqrt (hsSq R hR) * Real.sqrt (hsSq A hA) := by
      apply add_le_add
      · simpa only [hstar B hB, hsSq, b] using
          traceNorm_mul_le_of_isHilbertSchmidt (isHilbertSchmidt_star hB) hR h₁ b
      · simpa only [hstar R hR, hsSq, b] using
          traceNorm_mul_le_of_isHilbertSchmidt (isHilbertSchmidt_star hR) hA h₂ b
    _ = _ := by ring

/-- The native rational Cauchy factors have a relative squared Hilbert–Schmidt residual
on the full line. Their Gram difference has the stated trace-norm bound when the
deformed factor energy is at most the original factor energy. -/
theorem cauchy_slab_gram {a ε : ℝ} (ha : 0 < a) (hε' : ε < 1)
    (lo hi : ℝ) (φ j : ℝ → ℝ) (hj : Measurable j)
    (hweight : ∀ x, |j x - 1| ≤ ε)
    (hshift : ∀ x y, |φ x - φ y - (x - y)| ≤ ε * |x - y|) :
    ∃ (hK : MemLp (slabKernel a lo hi) 2 ((volume : Measure ℝ).prod volume))
      (hL : MemLp (deformedKernel a lo hi φ j) 2 ((volume : Measure ℝ).prod volume)),
      let A := integralKernelOp volume _ hK
      let B := integralKernelOp volume _ hL
      let hA := integralKernelOp_hilbertSchmidt volume _ hK
      let hB := integralKernelOp_hilbertSchmidt volume _ hL
      hsSq (B - A) (isHilbertSchmidt_sub hB hA) ≤
        (2 * ε / (1 - ε)) ^ 2 * hsSq A hA ∧
      ∃ hG : IsTraceClass (star B * B - star A * A),
        hsSq B hB ≤ hsSq A hA →
          traceNorm (star B * B - star A * A) hG ≤
            (4 * ε / (1 - ε)) * hsSq A hA := by
  have hε : 0 ≤ ε := (abs_nonneg (j 0 - 1)).trans (hweight 0)
  let K := slabKernel a lo hi
  let L := deformedKernel a lo hi φ j
  let c := 2 * ε / (1 - ε)
  have hc : 0 ≤ c := div_nonneg (by positivity) (by linarith)
  have hpoint (p : ℝ × ℝ) : ‖(L - K) p‖ ≤ c * ‖K p‖ := by
    by_cases hp : p.2 ∈ Icc lo hi
    · simpa [L, K, slabKernel, deformedKernel, hp, c] using
        resolvent_error ha hε hε' (hshift p.1 p.2)
          (weight_error hε'.le (hweight p.1) (hweight p.2))
    · simp [L, K, slabKernel, deformedKernel, hp]
  have hK : MemLp K 2 ((volume : Measure ℝ).prod volume) := slabKernel_memLp ha lo hi
  have hLip : LipschitzWith ⟨1 + ε, by positivity⟩ φ := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    change |φ x - φ y| ≤ (1 + ε) * |x - y|
    calc
      |φ x - φ y| ≤ |φ x - φ y - (x - y)| + |x - y| := by
        simpa only [sub_add_cancel] using abs_add_le (φ x - φ y - (x - y)) (x - y)
      _ ≤ (1 + ε) * |x - y| := by linarith [hshift x y]
  have hφ : Measurable φ := hLip.continuous.measurable
  have hLm : Measurable L := by
    unfold L deformedKernel denom
    exact (by fun_prop : Measurable _).indicator (measurable_snd measurableSet_Icc)
  have hL : MemLp L 2 ((volume : Measure ℝ).prod volume) := by
    apply (hK.const_smul (c + 1)).mono hLm.aestronglyMeasurable
    exact .of_forall fun p => by
      rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have ht := norm_add_le ((L - K) p) (K p)
      simp only [Pi.sub_apply, sub_add_cancel] at ht
      calc
        ‖L p‖ ≤ ‖L p - K p‖ + ‖K p‖ := ht
        _ ≤ c * ‖K p‖ + ‖K p‖ := add_le_add_left (hpoint p) _
        _ = (c + 1) * ‖K p‖ := by ring
  refine ⟨hK, hL, ?_⟩
  let A := integralKernelOp volume K hK
  let B := integralKernelOp volume L hL
  let hA := integralKernelOp_hilbertSchmidt volume K hK
  let hB := integralKernelOp_hilbertSchmidt volume L hL
  let b := (exists_hilbertBasis ℂ Line).choose_spec.choose
  let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
  let : SecondCountableTopology Line := Lp.SecondCountableTopology
  have hb : ⇑b = ((↑) : (exists_hilbertBasis ℂ Line).choose → Line) :=
    (exists_hilbertBasis ℂ Line).choose_spec.choose_spec
  let : Countable (exists_hilbertBasis ℂ Line).choose :=
    (D5.S3.Observer.HilbertGeometry.HilbertPathFundamentalTheorem.CountableBasisPort.countable_of_orthonormal
      (hb ▸ b.orthonormal)).to_subtype
  have hsub : integralKernelOp volume (L - K) (hL.sub hK) = B - A := by
    let kernels : Fin 2 → ℝ × ℝ → ℂ := ![L, K]
    let weights : Fin 2 → ℂ := ![1, -1]
    have hkernels (i : Fin 2) : MemLp (kernels i) 2 ((volume : Measure ℝ).prod volume) := by
      fin_cases i
      · exact hL
      · exact hK
    have heq (p : ℝ × ℝ) : (∑ i, weights i * kernels i p) = (L - K) p := by
      simp [Fin.sum_univ_two, kernels, weights, sub_eq_add_neg]
    have hsum : MemLp (fun p => ∑ i, weights i * kernels i p) 2
        ((volume : Measure ℝ).prod volume) := (hL.sub hK).ae_eq (.of_forall fun p => (heq p).symm)
    calc
      _ = integralKernelOp volume _ hsum :=
        integralKernelOp_congr_ae volume (hL.sub hK) hsum (.of_forall fun p => (heq p).symm)
      _ = ∑ i, weights i • integralKernelOp volume (kernels i) (hkernels i) :=
        kernelOp_weighted_sum kernels hkernels weights hsum
      _ = B - A := by
        ext1 f
        simp [Fin.sum_univ_two, kernels, weights, A, B, sub_eq_add_neg]
  have hres : hsSq (B - A) (isHilbertSchmidt_sub hB hA) ≤ c ^ 2 * hsSq A hA := by
    change (∑' i, ‖(B - A) (b i)‖ ^ 2) ≤ c ^ 2 * (∑' i, ‖A (b i)‖ ^ 2)
    rw [← hsub, integralKernelOp_basis_sq volume b,
      integralKernelOp_basis_sq volume b, ← integral_const_mul]
    apply integral_mono (KernelSections.kernel_sq_integrable volume (hL.sub hK))
      ((KernelSections.kernel_sq_integrable volume hK).const_mul _)
    intro p
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hpoint p) 2
  refine ⟨hres, ?_⟩
  obtain ⟨hG, hbound⟩ := gram_bound hA hB
  refine ⟨hG, fun henergy => ?_⟩
  change hsSq B hB ≤ hsSq A hA at henergy
  have he : 0 ≤ hsSq A hA := tsum_nonneg fun _ => sq_nonneg _
  have hr := (Real.sqrt_le_sqrt hres).trans_eq
    (by rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc])
  have hcoef : 4 * ε / (1 - ε) = 2 * c := by unfold c; ring
  calc
    _ ≤ _ := hbound
    _ ≤ (Real.sqrt (hsSq A hA) + Real.sqrt (hsSq A hA)) *
        (c * Real.sqrt (hsSq A hA)) :=
      mul_le_mul (add_le_add_left (Real.sqrt_le_sqrt henergy) _) hr
        (Real.sqrt_nonneg _) (by positivity)
    _ = 2 * c * (Real.sqrt (hsSq A hA)) ^ 2 := by ring
    _ = _ := by rw [Real.sq_sqrt he, hcoef]

end D5.S3.Analytic.Fourier.CauchySlabGram
