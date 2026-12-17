/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/RayChartExpression
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Ray Chart Expression for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.RayDepthScalarBounds

open MvPolynomial MvPowerSeries Real
open NymanTaylor (timeVariable directionVariable)

namespace NymanTaylor
namespace RayChartExpression

def T : TaylorExpression (Fin 3) := .coord 0
private def Z : TaylorExpression (Fin 3) := .coord 1
private def O : TaylorExpression (Fin 3) := .coord 2

def timeLinear (c : ℝ) : TaylorExpression (Fin 3) := .mul (.const c) T
def timeQuadratic (c : ℝ) : TaylorExpression (Fin 3) := .mul (.const c) (.mul T T)
def timeCubic (c : ℝ) : TaylorExpression (Fin 3) := .mul (.const c) (.mul (.mul T T) T)

noncomputable def depth (rho k slope : ℝ) (i : Fin 2) : TaylorExpression (Fin 3) :=
  let c := rayDepthCoeff rho k slope i
  .add (.add (timeLinear (c 1 0+c 0 1)) (timeQuadratic (c 2 0+c 1 1+c 0 2)))
    (timeCubic (c 3 0+c 2 1+c 1 2+c 0 3))

noncomputable def ratio (rho k s slope : ℝ) : TaylorExpression (Fin 3) :=
  let d := gapCoefficientAt rho k
  .add (timeLinear (d 1 1)) (timeQuadratic (d 2 1+(slope+s)*d 1 2))

noncomputable def values (rho k s slope : ℝ) (v z : ℝ × ℝ) : Fin 7 → TaylorExpression (Fin 3) :=
  let ratio := ratio rho k s slope
  ![T,timeLinear slope,depth rho k slope 0,depth rho k slope 1,
    .add (.mul (.const v.1) Z) (.mul (.const z.1) ratio),
    .add (.mul (.const v.2) Z) (.mul (.const z.2) ratio),O]

private theorem depth_series (rho k slope : ℝ) (i : Fin 2) :
    (depth rho k slope i).series =
      (MvPolynomial.rename Fin.castSucc (rayDepth rho k slope i) : MvPowerSeries (Fin 3) ℝ) := by
  rw [rayDepth_eq_cubic]
  simp only [depth, timeLinear, timeQuadratic, timeCubic, TaylorExpression.series, T,
    timeVariable, map_add, map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
    MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
    MvPolynomial.coe_C, MvPolynomial.coe_X, pow_succ, pow_zero, one_mul]
  rfl

private theorem ratio_series (rho k s slope : ℝ) :
    (ratio rho k s slope).series =
      (MvPolynomial.rename Fin.castSucc (rayRatioCorrection rho k s slope) : MvPowerSeries (Fin 3) ℝ) := by
  simp only [ratio, timeLinear, timeQuadratic, TaylorExpression.series, T,
    rayRatioCorrection, timeVariable, map_add, map_mul, map_pow, MvPolynomial.rename_C, MvPolynomial.rename_X,
    MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
    MvPolynomial.coe_C, MvPolynomial.coe_X, pow_succ, pow_zero, one_mul]
  rfl

theorem values_series (rho k s slope : ℝ) (v z : ℝ × ℝ) (i : Fin 7) :
    (values rho k s slope v z i).series =
      (retainSpatialOffset (rayChartPolynomial rho k s slope v z) i : MvPowerSeries (Fin 3) ℝ) := by
  have hRatio := ratio_series rho k s slope
  fin_cases i <;>
    simp [values, retainSpatialOffset, rayChartPolynomial, timeVariable, directionVariable,
      T, Z, O, timeLinear, TaylorExpression.series,
      depth_series, hRatio, MvPolynomial.coe_add, MvPolynomial.coe_mul,
      MvPolynomial.coe_C, MvPolynomial.coe_X]
  all_goals rfl

theorem values_evalZero (rho k s slope : ℝ) (v z : ℝ × ℝ) (i : Fin 7) :
    (values rho k s slope v z i).eval 0 = 0 := by
  rw [← expression_series_constantCoeff, values_series]
  exact retainedSpatialOffset_has_zero_constants rho k s slope v z i


end RayChartExpression
end NymanTaylor
