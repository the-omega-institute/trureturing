/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SpatialRayBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Spatial Ray Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.PolarJetArithmetic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.ActualStationaryJetBounds

open Finset Finsupp MvPowerSeries
open NymanTaylor (timeVariable directionVariable rayDepth_eval rayProjection)

open NymanTaylor (stationarySeries_constantCoeff_zero)

namespace NymanTaylor

private theorem polynomial_constantCoeff (p : MvPolynomial (Fin 2) ℝ) :
    (p : BiSeries).constantCoeff = p.eval 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, MvPolynomial.eval_zero]
  simp [MvPolynomial.constantCoeff]

private theorem rayDepth_eval_zero (rho k slope : ℝ) (i : Fin 2) :
    (rayDepth rho k slope i).eval 0 = 0 := by
  rw [rayDepth_eval]
  have hZero : rayProjection slope 0 = 0 := map_zero _
  rw [hZero, MvPolynomial.eval_zero, constantCoeff_truncTotal_eq_ite]
  simp [stationarySeries_constantCoeff_zero]

theorem rayChart_has_zero_constants (rho k s slope : ℝ) (v z : ℝ × ℝ) (i : Fin 7) :
    (rayChartPolynomial rho k s slope v z i : BiSeries).constantCoeff = 0 := by
  rw [polynomial_constantCoeff]
  fin_cases i <;> simp [rayChartPolynomial, timeVariable, directionVariable, rayOffset,
    rayRatioCorrection] <;> simpa only [← MvPolynomial.eval_zero] using rayDepth_eval_zero rho k slope _

private def chartVariables : List (Fin 7) := [0,1,2,3,4,5,6]

def rayEnergyBounds (P : JetBounds (Fin 7)) (Q : Fin 7 → JetBounds (Fin 2)) :
    JetBounds (Fin 2) :=
  ((P.pderiv 6).pderiv 6).spatialAverage chartVariables 6 1 (-1) Q 3

def rayMixedBounds (P : JetBounds (Fin 7)) (Q : Fin 7 → JetBounds (Fin 2)) :
    JetBounds (Fin 2) :=
  (P.pderiv 6).spatialAverage chartVariables 6 1 0 Q 3

def raySeparationBounds (P : JetBounds (Fin 7)) (Q : Fin 7 → JetBounds (Fin 2)) :
    JetBounds (Fin 2) :=
  JetBounds.substitute chartVariables P Q 3

variable {rho k s slope : ℝ} {base v z : ℝ × ℝ} {P : JetBounds (Fin 7)}
variable {Q : Fin 7 → JetBounds (Fin 2)}

private abbrev RayInputBounds
    (rho k s slope : ℝ) (v z : ℝ × ℝ) (Q : Fin 7 → JetBounds (Fin 2)) : Prop :=
  ∀ i, (Q i).Encloses (rayChartPolynomial rho k s slope v z i : BiSeries) 3

theorem rayEnergyBounds_sound
    (hP : P.Encloses (spatialExpression rho k base).1.series 5)
    (hQ : RayInputBounds rho k s slope v z Q) :
    (rayEnergyBounds P Q).Encloses (rayEnergyPolynomial rho k s slope base v z : BiSeries) 3 := by
  simpa only [rayEnergyBounds, rayEnergyPolynomial, Rat.cast_one, Rat.cast_neg] using
    JetBounds.spatialAverage_sound (coordinates := chartVariables) (by decide) (by decide)
      (JetBounds.pderiv_sound (JetBounds.pderiv_sound hP 6) 6) hQ
      (rayChart_has_zero_constants rho k s slope v z) 6 1 (-1)

theorem rayMixedBounds_sound
    (hP : P.Encloses (spatialExpression rho k base).2.1.series 4)
    (hQ : RayInputBounds rho k s slope v z Q) :
    (rayMixedBounds P Q).Encloses (rayMixedPolynomial rho k s slope base v z : BiSeries) 3 := by
  simpa only [rayMixedBounds, rayMixedPolynomial, Rat.cast_one, Rat.cast_zero] using
    JetBounds.spatialAverage_sound (coordinates := chartVariables) (by decide) (by decide)
      (JetBounds.pderiv_sound hP 6) hQ (rayChart_has_zero_constants rho k s slope v z) 6 1 0

theorem raySeparationBounds_sound
    (hP : P.Encloses (spatialExpression rho k base).2.2.series 3)
    (hQ : RayInputBounds rho k s slope v z Q) :
    (raySeparationBounds P Q).Encloses (raySeparationPolynomial rho k s slope base v z : BiSeries) 3 :=
  JetBounds.substitutePolynomial_sound (coordinates := chartVariables)
    (by decide) (by decide) hP hQ (rayChart_has_zero_constants rho k s slope v z) le_rfl


end NymanTaylor
