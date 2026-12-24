/- GID: D5/S3/Analytic/Fourier/CauchyCompound/ProductAction
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/ProductAction
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Coordinate factorization of the exact continued Cauchy product operator. -/

import D5.S3.Analytic.Fourier.CauchyCompound.CoordinateAction
import D5.S3.Analytic.Fourier.CauchyCompound.Exterior

/-! # Coordinate factorization of the continued Cauchy operator -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyCompound.ProductAction

open MeasureTheory Set
open CauchyCompoundMoment CoordinateAction Exterior
open scoped ENNReal

noncomputable section

/-- The natural Lebesgue measure on the scalar interval. -/
abbrev intervalMeasure (m : ℝ) : Measure ℝ := volume.restrict (Ioo 0 m)

private theorem scalarKernel_memLp {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) :
    MemLp (fun p : ℝ × ℝ => (continuedCauchy N b p.1 p.2 : ℂ)) 2
      ((intervalMeasure m).prod (intervalMeasure m)) := by
  let e := MeasurableEquiv.funUnique (Fin 1) ℝ
  have he : MeasurePreserving e (cubeMeasure 1 m) (intervalMeasure m) :=
    measurePreserving_funUnique (intervalMeasure m) (Fin 1)
  simpa [Function.comp_def, Prod.map, e, productKernel, Fin.prod_univ_one] using
    (productKernel_memLp (k := 1) hN hm hb).comp_measurePreserving
      ((he.symm e).prod (he.symm e))

/-- The scalar operator of the exact continued Cauchy kernel. -/
def continuedCauchyScalarOp {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) :
    Lp ℂ 2 (intervalMeasure m) →L[ℂ] Lp ℂ 2 (intervalMeasure m) :=
  NullConeGravity.integralKernelOp _ (fun p => (continuedCauchy N b p.1 p.2 : ℂ))
    (scalarKernel_memLp hN hm hb)

/-- The scalar operator uses the signed kernel with respect to restricted Lebesgue measure. -/
theorem continuedCauchyScalarOp_ae {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) (f : Lp ℂ 2 (intervalMeasure m)) :
    (continuedCauchyScalarOp hN hm hb f : ℝ → ℂ) =ᵐ[intervalMeasure m]
      fun u => ∫ x, (continuedCauchy N b u x : ℂ) * f x ∂intervalMeasure m :=
  NullConeGravity.integralKernelOp_ae _ _ _ f

/-- The Cauchy product kernel is the product of the bounded scalar actions in all slots. -/
theorem continuedCauchyProductOp_eq_actOn (k : ℕ) {N m b : ℝ} (hN : 0 < N) (hm : 0 < m)
    (hb : b ∈ Icc (-N) N) :
    continuedCauchyProductOp k hN hm hb =
      actOn (Finset.univ : Finset (Fin k)) (fun _ => continuedCauchyScalarOp hN hm hb) := by
  apply eq_of_pure
  intro f
  rw [actOn_pure]
  simp only [Finset.mem_univ, ite_true]
  apply Lp.ext
  have hK := productKernel_memLp (k := k) hN hm hb
  refine (NullConeGravity.integralKernelOp_ae (cubeMeasure k m) _ hK (pure f)).trans ?_
  have hr := (pure_ae (fun i => continuedCauchyScalarOp hN hm hb (f i))).trans
    (ae_eval_prod (fun i => continuedCauchyScalarOp_ae hN hm hb (f i)))
  filter_upwards [hr] with U hU
  rw [hU]
  calc
    _ = ∫ X, ∏ i, ((continuedCauchy N b (U i) (X i) : ℂ) * f i (X i)) ∂cubeMeasure k m := by
      apply integral_congr_ae
      filter_upwards [pure_ae f] with X hX
      change productKernel N b U X * pure f X = _
      rw [hX, productKernel, Finset.prod_mul_distrib]
    _ = _ := integral_fintype_prod_eq_prod
      (fun i x => (continuedCauchy N b (U i) x : ℂ) * f i x)
      (μ := fun _ => intervalMeasure m)

end
end D5.S3.Analytic.Fourier.CauchyCompound.ProductAction
