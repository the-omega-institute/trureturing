/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/RayDepthCoefficients
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Ray Depth Coefficients for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.ReducedRayReadoutBounds

open Finset Finsupp
open NymanTaylor (rayDepth_eval rayProjection_apply timeVariable)

open NymanTaylor (stationarySeries_constantCoeff_zero)

namespace NymanTaylor
noncomputable section

def rayDepthCoeff (rho k slope : ℝ) (i : Fin 2) (a b : ℕ) : ℝ :=
  let p := stationarySeries (stationaryGradientSeries rho k) (stationaryCurvature rho) 3 i
  p.coeff (exponent a b)*slope^b

theorem rayDepth_eq_cubic (rho k slope : ℝ) (i : Fin 2) :
    let c := rayDepthCoeff rho k slope i
    rayDepth rho k slope i =
      MvPolynomial.C (c 1 0+c 0 1)*timeVariable+
      MvPolynomial.C (c 2 0+c 1 1+c 0 2)*timeVariable^2+
      MvPolynomial.C (c 3 0+c 2 1+c 1 2+c 0 3)*timeVariable^3 := by
  intro c
  apply MvPolynomial.funext
  intro x
  rw [rayDepth_eval, rayProjection_apply, truncTotal_four_eq_cubic, cubicPolynomial_eval]
  simp only [timeVariable, map_add, map_mul, map_pow, MvPolynomial.eval_C,
    MvPolynomial.eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    show exponent 0 0 = 0 by simp [exponent],
    MvPowerSeries.coeff_zero_eq_constantCoeff, stationarySeries_constantCoeff_zero, zero_add]
  unfold c rayDepthCoeff
  ring


end
end NymanTaylor
