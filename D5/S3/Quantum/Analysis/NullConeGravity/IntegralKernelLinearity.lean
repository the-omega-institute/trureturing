/- GID: D5/S3/Quantum/Analysis/NullConeGravity/IntegralKernelLinearity
   generality: G
   mirror-B: D5/B/S3/Quantum/Analysis/NullConeGravity/IntegralKernelLinearity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite weighted linearity of the Lebesgue integral-kernel operator. -/

import D5.S3.Quantum.Analysis.NullConeGravity.NullDiamondKernelHS
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option autoImplicit false

noncomputable section

open MeasureTheory

namespace NullConeGravity

local notation "μ" => (volume : Measure ℝ)

/-- A finite weighted sum of square-integrable kernels induces the same weighted sum
of their operators on complex Lebesgue L². -/
theorem kernelOp_weighted_sum {ι : Type*} [Fintype ι]
    (K : ι → ℝ × ℝ → ℂ) (hK : ∀ i, MemLp (K i) 2 ((μ).prod μ)) (c : ι → ℂ)
    (hS : MemLp (fun xy => ∑ i, c i * K i xy) 2 ((μ).prod μ)) :
    integralKernelOp μ _ hS = ∑ i, c i • integralKernelOp μ (K i) (hK i) := by
  classical
  ext1 v
  simp only [sum_apply, smul_apply]
  apply Lp.ext
  have hv : ∀ᵐ x ∂μ, ∀ i, (integralKernelOp μ (K i) (hK i) v) x =
      ∫ y, K i (x, y) * v y :=
    ae_all_iff.2 fun i => integralKernelOp_ae μ (K i) (hK i) v
  have hi : ∀ᵐ x ∂μ, ∀ i, Integrable (fun y => K i (x, y) * v y) μ := by
    apply ae_all_iff.2
    intro i
    have hm := (hK i).aestronglyMeasurable.prodMk_left
    have hsq := (memLp_two_iff_integrable_sq_norm (hK i).aestronglyMeasurable).1 (hK i)
    filter_upwards [hm, hsq.prod_right_ae] with x hx hxi
    exact ((memLp_two_iff_integrable_sq_norm hx).2 hxi).integrable_mul (Lp.memLp v)
  filter_upwards [integralKernelOp_ae μ _ hS v,
    Lp.coeFn_fun_finsetSum Finset.univ (fun i => c i • integralKernelOp μ (K i) (hK i) v),
    ae_all_iff.2 (fun i => Lp.coeFn_smul (c i) (integralKernelOp μ (K i) (hK i) v)), hv, hi]
    with x hleft hright hsmul hx hint
  rw [hleft, hright]
  simp only [hsmul, Pi.smul_apply, hx, smul_eq_mul]
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => (hint i).const_mul _)]
  simp_rw [integral_const_mul]

end NullConeGravity
