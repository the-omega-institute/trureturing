/- GID: D5/S3/Quantum/Analysis/IntegralKernelGram
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/IntegralKernelGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact Hilbert–Schmidt norms and Gram products of complex integral kernels. -/

import D5.S3.Quantum.Analysis.NullConeGravity.NullDiamondKernelHS
import OmegaBuild.Commands

/-! # Exact Hilbert–Schmidt norms and Gram kernels -/

compile_only_with_mathlib

set_option autoImplicit false

noncomputable section

open Filter HilbertSchmidt MeasureTheory MeasureTheory.Measure
open scoped ENNReal InnerProductSpace ComplexConjugate ComplexOrder

namespace NullConeGravity

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

private theorem lp_norm_sq {f : X → ℂ} (hf : MemLp f 2 μ) :
    ‖hf.toLp f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [Lp.norm_toLp, hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [ENNReal.toReal_ofReal (by positivity), show (2 : ℝ)⁻¹ = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow, Real.sq_sqrt (integral_nonneg fun x => sq_nonneg _)]

private theorem lp_norm_sq_integral (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  rw [← lp_norm_sq μ (Lp.memLp f), Lp.toLp_coeFn]

private theorem kernel_sq_integrable {K : X × X → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    Integrable (fun p => ‖K p‖ ^ 2) (μ.prod μ) :=
  (memLp_two_iff_integrable_sq_norm hK.aestronglyMeasurable).1 hK

variable [SFinite μ]

private theorem kernel_section_memLp {K : X × X → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    ∀ᵐ x ∂μ, MemLp (fun y => K (x, y)) 2 μ := by
  filter_upwards [hK.aestronglyMeasurable.prodMk_left, (kernel_sq_integrable μ hK).prod_right_ae]
    with x hmeas hint
  exact (memLp_two_iff_integrable_sq_norm hmeas).2 hint

private theorem kernel_mass_integrable {K : X × X → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    Integrable (fun x => ∫ y, ‖K (x, y)‖ ^ 2 ∂μ) μ := by
  have hint := kernel_sq_integrable μ hK
  simpa only [Real.norm_eq_abs, abs_pow, abs_norm] using
    ((integrable_prod_iff hint.aestronglyMeasurable).1 hint).2

private def kernelEval (K : X × X → ℂ) (f : Lp ℂ 2 μ) (x : X) : ℂ :=
  ∫ y, K (x, y) * f y ∂μ

omit [SFinite μ] in
private theorem section_inner {k : X → ℂ} (hk : MemLp k 2 μ) (f : Lp ℂ 2 μ) :
    ⟪hk.star.toLp (star k), f⟫_ℂ = ∫ y, k y * f y ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hk.star.coeFn_toLp] with y hy
  rw [RCLike.inner_apply', hy]
  simp

omit [SFinite μ] in
private theorem section_norm {k : X → ℂ} (hk : MemLp k 2 μ) :
    ‖hk.star.toLp (star k)‖ ^ 2 = ∫ y, ‖k y‖ ^ 2 ∂μ := by
  rw [lp_norm_sq]
  simp

private theorem memLp_conj_swap {K : X × X → ℂ} (hK : MemLp K 2 (μ.prod μ)) :
    MemLp (fun p : X × X => conj (K (p.2, p.1))) 2 (μ.prod μ) :=
  hK.star.comp_measurePreserving measurePreserving_swap

omit [SFinite μ] in
private theorem memLp_separated (f g : Lp ℂ 2 μ) :
    MemLp (fun p : X × X => conj (f p.1) * g p.2) 2 (μ.prod μ) := by
  have hf := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  have hg := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)
  have hm : AEStronglyMeasurable (fun p : X × X => conj (f p.1) * g p.2) (μ.prod μ) :=
    (Lp.memLp f).star.aestronglyMeasurable.comp_fst.mul (Lp.aestronglyMeasurable g).comp_snd
  refine (memLp_two_iff_integrable_sq_norm hm).mpr ?_
  simpa only [norm_mul, Complex.norm_conj, mul_pow] using hf.mul_prod hg

/-- Parseval and Tonelli identify the squared column sum with the full kernel integral. -/
theorem integralKernelOp_basis_sq {w : Set (Lp ℂ 2 μ)} [Countable w]
    (b : HilbertBasis w ℂ (Lp ℂ 2 μ)) (K : X × X → ℂ) (hK : MemLp K 2 (μ.prod μ)) :
    (∑' i, ‖integralKernelOp μ K hK (b i)‖ ^ 2) =
      ∫ p, ‖K p‖ ^ 2 ∂(μ.prod μ) := by
  classical
  let v (i : w) := integralKernelOp μ K hK (b i)
  let g (i : w) (x : X) := ‖v i x‖ ^ 2
  have hg (i : w) : Integrable (g i) μ :=
    (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable (v i))).1 (Lp.memLp (v i))
  have hsum : Summable (fun i => ‖v i‖ ^ 2) :=
    summable_norm_sq_apply_of_hilbertBasis w b (integralKernelOp_hilbertSchmidt μ K hK)
  have he : ∀ᵐ x ∂μ,
      (∑' i, ENNReal.ofReal (g i x)) = ENNReal.ofReal (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) := by
    have hv : ∀ᵐ x ∂μ, ∀ i, v i x = kernelEval μ K (b i) x :=
      ae_all_iff.2 fun i => integralKernelOp_ae μ K hK (b i)
    filter_upwards [hv, kernel_section_memLp μ hK] with x hx hsec
    let u := hsec.star.toLp (star (fun y => K (x, y)))
    have heq (i : w) : g i x = ‖⟪b i, u⟫_ℂ‖ ^ 2 := by
      change ‖v i x‖ ^ 2 = _
      rw [hx, kernelEval, ← section_inner μ hsec, norm_inner_symm]
    have hp : HasSum (fun i => g i x) (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) := by
      simp_rw [heq]
      rw [← section_norm μ hsec]
      exact hasSum_norm_sq_inner_basis b u
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hp.summable, hp.tsum_eq]
  have hleft : 0 ≤ ∑' i, ‖v i‖ ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  have hright : 0 ≤ ∫ p, ‖K p‖ ^ 2 ∂(μ.prod μ) := integral_nonneg fun _ => sq_nonneg _
  apply (ENNReal.ofReal_eq_ofReal_iff hleft hright).1
  calc
    ENNReal.ofReal (∑' i, ‖v i‖ ^ 2) = ∑' i, ∫⁻ x, ENNReal.ofReal (g i x) ∂μ := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
      congr 1
      funext i
      rw [lp_norm_sq_integral μ (v i), ofReal_integral_eq_lintegral_ofReal (hg i)
        (Eventually.of_forall fun _ => sq_nonneg _)]
    _ = ∫⁻ x, ∑' i, ENNReal.ofReal (g i x) ∂μ :=
      (lintegral_tsum fun i => (hg i).aemeasurable.ennreal_ofReal).symm
    _ = ∫⁻ x, ENNReal.ofReal (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) ∂μ := lintegral_congr_ae he
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (kernel_mass_integrable μ hK)
        (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _),
        ← integral_prod _ (kernel_sq_integrable μ hK)]

/-- The trace of the positive square is the full squared kernel integral. -/
theorem integralKernelOp_trace_star_mul {w : Set (Lp ℂ 2 μ)} [Countable w]
    (b : HilbertBasis w ℂ (Lp ℂ 2 μ)) (K : X × X → ℂ) (hK : MemLp K 2 (μ.prod μ)) :
    let A := integralKernelOp μ K hK
    trace (star A * A)
        (isTraceClass_star_mul_self_of_isHilbertSchmidt (integralKernelOp_hilbertSchmidt μ K hK)) =
      ((∫ p, ‖K p‖ ^ 2 ∂(μ.prod μ) : ℝ) : ℂ) := by
  let A := integralKernelOp μ K hK
  let hA := integralKernelOp_hilbertSchmidt μ K hK
  change trace (star A * A) (isTraceClass_star_mul_self_of_isHilbertSchmidt hA) = _
  rw [trace_eq_of_hilbertBasis_of_nonneg (star_mul_self_nonneg A) _ b]
  have hdiag (i : w) : ⟪b i, (star A * A) (b i)⟫_ℂ = (‖A (b i)‖ ^ 2 : ℝ) := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  simp_rw [hdiag]
  rw [← Complex.ofReal_tsum, integralKernelOp_basis_sq μ b K hK]

/-- A Gram kernel obtained by integrating columns represents the product of the adjoint
of the feature operator with the feature operator. -/
theorem integralKernelOp_gram (K : X × X → ℂ) (hK : MemLp K 2 (μ.prod μ))
    (hG : MemLp (fun p : X × X => ∫ a, conj (K (a, p.1)) * K (a, p.2) ∂μ)
      2 (μ.prod μ)) :
    integralKernelOp μ _ hG = star (integralKernelOp μ K hK) * integralKernelOp μ K hK := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def,
    integralKernelOp_adjoint]
  ext1 f
  apply Lp.ext
  filter_upwards [integralKernelOp_ae μ _ hG f,
    integralKernelOp_ae μ _ (memLp_conj_swap μ hK) (integralKernelOp μ K hK f),
    kernel_section_memLp μ (memLp_conj_swap μ hK)] with x hx hy hsec
  rw [hx, ContinuousLinearMap.comp_apply, hy]
  have ha : Integrable (Function.uncurry fun a y =>
      conj (K (a, x)) * (K (a, y) * f y)) (μ.prod μ) := by
    have hsep := memLp_separated μ (hsec.star.toLp _) f
    apply (hK.integrable_mul hsep).congr
    have hh : ∀ᵐ p : X × X ∂μ.prod μ, (hsec.star.toLp _) p.1 = K (p.1, x) :=
      (quasiMeasurePreserving_fst (ν := μ)).ae (by
        filter_upwards [hsec.star.coeFn_toLp] with a ha'
        simpa using ha')
    filter_upwards [hh] with p hp
    change (K p * (conj ((hsec.star.toLp _) p.1) * f p.2)) =
      conj (K (p.1, x)) * (K p * f p.2)
    rw [hp]
    ring
  calc
    _ = ∫ y, ∫ a, conj (K (a, x)) * (K (a, y) * f y) ∂μ ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun y => by
        change (∫ a, conj (K (a, x)) * K (a, y) ∂μ) * f y =
          ∫ a, conj (K (a, x)) * (K (a, y) * f y) ∂μ
        rw [← integral_mul_const]
        simp only [mul_assoc]
    _ = ∫ a, ∫ y, conj (K (a, x)) * (K (a, y) * f y) ∂μ ∂μ :=
      (integral_integral_swap ha).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [integralKernelOp_ae μ K hK f] with a ha'
      rw [ha', integral_const_mul]

end NullConeGravity
