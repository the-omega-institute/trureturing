/- GID: D5/S3/Quantum/Analysis/Wigner/IntegralKernelGram
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/Wigner/IntegralKernelGram
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact Hilbert–Schmidt norms and Gram products of complex integral kernels. -/

import D5.S3.Quantum.Analysis.NullConeGravity.IntegralKernel.Composition

/-! # Exact Hilbert–Schmidt norms and Gram kernels -/

set_option autoImplicit false

noncomputable section

open Filter HilbertSchmidt MeasureTheory MeasureTheory.Measure
open scoped ENNReal InnerProductSpace ComplexConjugate ComplexOrder

namespace NullConeGravity

variable {X : Type*} [MeasurableSpace X] (μ : Measure X)

variable [SFinite μ]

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
    have hv : ∀ᵐ x ∂μ, ∀ i, v i x = KernelSections.kernelEval μ K (b i) x :=
      ae_all_iff.2 fun i => integralKernelOp_ae μ K hK (b i)
    filter_upwards [hv, KernelSections.kernel_section_memLp μ hK] with x hx hsec
    let u := hsec.star.toLp (star (fun y => K (x, y)))
    have heq (i : w) : g i x = ‖⟪b i, u⟫_ℂ‖ ^ 2 := by
      change ‖v i x‖ ^ 2 = _
      rw [hx, KernelSections.kernelEval, ← KernelSections.section_inner μ hsec, norm_inner_symm]
    have hp : HasSum (fun i => g i x) (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) := by
      simp_rw [heq]
      rw [← KernelSections.section_norm μ hsec]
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
      rw [KernelSections.lp_norm_sq_integral μ (v i), ofReal_integral_eq_lintegral_ofReal (hg i)
        (Eventually.of_forall fun _ => sq_nonneg _)]
    _ = ∫⁻ x, ∑' i, ENNReal.ofReal (g i x) ∂μ :=
      (lintegral_tsum fun i => (hg i).aemeasurable.ennreal_ofReal).symm
    _ = ∫⁻ x, ENNReal.ofReal (∫ y, ‖K (x, y)‖ ^ 2 ∂μ) ∂μ := lintegral_congr_ae he
    _ = _ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (KernelSections.kernel_mass_integrable μ hK)
        (Eventually.of_forall fun _ => integral_nonneg fun _ => sq_nonneg _),
        ← integral_prod _ (KernelSections.kernel_sq_integrable μ hK)]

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
  rw [ContinuousLinearMap.star_eq_adjoint, integralKernelOp_adjoint]
  exact integralKernelOp_comp μ _ _ K hG (KernelSections.memLp_conj_swap μ hK) hK
    (Eventually.of_forall fun _ => rfl)

end NullConeGravity
