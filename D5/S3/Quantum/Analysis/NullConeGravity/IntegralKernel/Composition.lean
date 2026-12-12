/- GID: D5/S3/Quantum/Analysis/NullConeGravity/IntegralKernel/Composition
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/IntegralKernel/Composition
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Composition of square-integrable integral kernels over an s-finite measure. -/

import D5.S3.Quantum.Analysis.NullConeGravity.NullDiamondKernelHS
import Mathlib.MeasureTheory.Integral.Prod

/-! # Composition of integral-kernel operators -/

set_option autoImplicit false

noncomputable section

open MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate

namespace NullConeGravity

/-- A product-almost-everywhere identity for square-integrable kernels identifies
the resulting integral operator with the composition of the two factor operators. -/
theorem integralKernelOp_comp {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (K F G : X × X → ℂ)
    (hK : MemLp K 2 (μ.prod μ)) (hF : MemLp F 2 (μ.prod μ)) (hG : MemLp G 2 (μ.prod μ))
    (h : ∀ᵐ p ∂μ.prod μ, K p = ∫ t, F (p.1, t) * G (t, p.2) ∂μ) :
    integralKernelOp μ K hK = integralKernelOp μ F hF * integralKernelOp μ G hG := by
  rw [ContinuousLinearMap.mul_def]
  ext1 f
  apply Lp.ext
  filter_upwards [integralKernelOp_ae μ K hK f,
    integralKernelOp_ae μ F hF (integralKernelOp μ G hG f),
    KernelSections.kernel_section_memLp μ hF, ae_ae_of_ae_prod h] with x hx hy hsec hxy
  rw [hx, ContinuousLinearMap.comp_apply, hy]
  have hi : Integrable (Function.uncurry fun t y => F (x, t) * (G (t, y) * f y)) (μ.prod μ) := by
    have hv := hsec.star.coeFn_toLp
    have hsep := KernelSections.memLp_separated μ (hsec.star.toLp _) f
    apply (hG.integrable_mul hsep).congr
    filter_upwards [(quasiMeasurePreserving_fst (ν := μ)).ae hv] with p hp
    change G p * (conj ((hsec.star.toLp _) p.1) * f p.2) = _
    rw [hp]
    change G p * (star (star (F (x, p.1))) * f p.2) = F (x, p.1) * (G p * f p.2)
    rw [star_star]
    ring
  calc
    _ = ∫ y, ∫ t, F (x, t) * (G (t, y) * f y) ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [hxy] with y hKxy
      change K (x, y) * f y = ∫ t, F (x, t) * (G (t, y) * f y) ∂μ
      rw [hKxy, ← integral_mul_const]
      simp only [mul_assoc]
    _ = ∫ t, ∫ y, F (x, t) * (G (t, y) * f y) ∂μ ∂μ :=
      (integral_integral_swap hi).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [integralKernelOp_ae μ G hG f] with t ht
      rw [ht, integral_const_mul]

end NullConeGravity
