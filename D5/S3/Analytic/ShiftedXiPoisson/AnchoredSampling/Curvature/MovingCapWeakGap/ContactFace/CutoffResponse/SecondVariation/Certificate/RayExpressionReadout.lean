/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/RayExpressionReadout
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Ray Expression Readout for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.RayChartExpression

open MvPowerSeries
namespace NymanTaylor

noncomputable abbrev rayExpression (rho k s slope : ℝ) (base v z : ℝ × ℝ) :
    TaylorExpression (Fin 3) × TaylorExpression (Fin 3) × TaylorExpression (Fin 3) :=
  let Q := RayChartExpression.values rho k s slope v z
  let P := spatialExpression rho k base
  (TaylorExpressionSubstitution.replace Q P.1,
    TaylorExpressionSubstitution.replace Q P.2.1,
    TaylorExpressionSubstitution.replace Q P.2.2)

private theorem rayExpression_energy_series (rho k s slope : ℝ) (base v z : ℝ × ℝ) :
    let Q := rayChartPolynomial rho k s slope v z
    (rayExpression rho k s slope base v z).1.series =
      (spatialExpression rho k base).1.series.subst
        (fun i => (retainSpatialOffset Q i : MvPowerSeries (Fin 3) ℝ)) := by
  intro Q
  rw [TaylorExpressionSubstitution.series_replace _ (RayChartExpression.values_evalZero rho k s slope v z)]
  simp only [RayChartExpression.values_series, Q]

private theorem rayExpression_mixed_series (rho k s slope : ℝ) (base v z : ℝ × ℝ) :
    let Q := rayChartPolynomial rho k s slope v z
    (rayExpression rho k s slope base v z).2.1.series =
      (spatialExpression rho k base).2.1.series.subst
        (fun i => (retainSpatialOffset Q i : MvPowerSeries (Fin 3) ℝ)) := by
  intro Q
  rw [TaylorExpressionSubstitution.series_replace _ (RayChartExpression.values_evalZero rho k s slope v z)]
  simp only [RayChartExpression.values_series, Q]

theorem rayExpression_energy_bounds {rho k s slope : ℝ} {base v z : ℝ × ℝ}
    {P : JetBounds (Fin 3)} {O : JetBounds (Fin 2)}
    (hP : P.Encloses (rayExpression rho k s slope base v z).1.series 5)
    (hO : O.Encloses (rayOffset rho k s slope : BiSeries) 3) :
    (reducedRayEnergyBounds P O).Encloses
      (rayEnergyPolynomial rho k s slope base v z : BiSeries) 3 := by
  rw [rayExpression_energy_series] at hP
  exact reducedRayEnergyBounds_sound hP hO

theorem rayExpression_mixed_bounds {rho k s slope : ℝ} {base v z : ℝ × ℝ}
    {P : JetBounds (Fin 3)} {O : JetBounds (Fin 2)}
    (hP : P.Encloses (rayExpression rho k s slope base v z).2.1.series 4)
    (hO : O.Encloses (rayOffset rho k s slope : BiSeries) 3) :
    (reducedRayMixedBounds P O).Encloses
      (rayMixedPolynomial rho k s slope base v z : BiSeries) 3 := by
  rw [rayExpression_mixed_series] at hP
  exact reducedRayMixedBounds_sound hP hO


end NymanTaylor
