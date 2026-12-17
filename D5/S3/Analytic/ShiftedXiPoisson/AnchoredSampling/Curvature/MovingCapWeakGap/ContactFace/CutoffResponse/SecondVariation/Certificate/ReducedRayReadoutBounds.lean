/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/ReducedRayReadoutBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Reduced Ray Readout Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.ReducedRayTaylor

open Finset Finsupp MvPowerSeries
namespace NymanTaylor

private def spatialChartCoordinates : List (Fin 3) := [0,1,2]

def restoredOffsetBounds (I : JetBounds (Fin 2)) : Fin 3 → JetBounds (Fin 2) :=
  ![JetBounds.coordinate 0,JetBounds.coordinate 1,I]

theorem restoredOffsetBounds_sound {rho k s slope : ℝ} {v z : ℝ × ℝ} {I : JetBounds (Fin 2)}
    (hI : I.Encloses (rayOffset rho k s slope : BiSeries) 3) (i : Fin 3) :
    let Q := rayChartPolynomial rho k s slope v z
    (restoredOffsetBounds I i).Encloses (restoreSpatialOffset Q i : BiSeries) 3 := by
  intro Q
  fin_cases i
  · simp [restoreSpatialOffset, restoredOffsetBounds, MvPolynomial.coe_X]
    exact JetBounds.coordinate_sound 0 3
  · simp [restoreSpatialOffset, restoredOffsetBounds, MvPolynomial.coe_X]
    exact JetBounds.coordinate_sound 1 3
  · exact hI

def reducedRayEnergyBounds (P : JetBounds (Fin 3)) (O : JetBounds (Fin 2)) : JetBounds (Fin 2) :=
  ((P.pderiv 2).pderiv 2).spatialAverage spatialChartCoordinates 2 1 (-1) (restoredOffsetBounds O) 3

theorem reducedRayEnergyBounds_sound {rho k s slope : ℝ} {base v z : ℝ × ℝ}
    {P : JetBounds (Fin 3)} {O : JetBounds (Fin 2)}
    (hP : let Q := rayChartPolynomial rho k s slope v z
      P.Encloses ((spatialExpression rho k base).1.series.subst
        (fun i => (retainSpatialOffset Q i : MvPowerSeries (Fin 3) ℝ))) 5)
    (hO : O.Encloses (rayOffset rho k s slope : BiSeries) 3) :
    (reducedRayEnergyBounds P O).Encloses
      (rayEnergyPolynomial rho k s slope base v z : BiSeries) 3 := by
  let Q := rayChartPolynomial rho k s slope v z
  have hJ := restoredOffsetBounds_sound (v := v) (z := z) hO
  have hB := JetBounds.spatialAverage_sound (coordinates := spatialChartCoordinates)
    (by decide) (by decide) (JetBounds.pderiv_sound (JetBounds.pderiv_sound hP 2) 2)
    hJ (restoredSpatialOffset_has_zero_constants rho k s slope v z) 2 1 (-1)
  have hEq := reducedRayEnergy_truncation rho k s slope base v z
  have hCoeff (m : Fin 2 →₀ ℕ) (hm : m.degree < 3) := congrArg
    (fun t : BiPolynomial => t.coeff m) hEq
  intro m hm
  have h := hCoeff m hm
  simp only [coeff_truncTotal _ hm] at h
  rw [h]
  simpa only [reducedRayEnergyBounds, Rat.cast_one, Rat.cast_neg] using hB m hm

def reducedRayMixedBounds (P : JetBounds (Fin 3)) (O : JetBounds (Fin 2)) : JetBounds (Fin 2) :=
  (P.pderiv 2).spatialAverage spatialChartCoordinates 2 1 0 (restoredOffsetBounds O) 3

theorem reducedRayMixedBounds_sound {rho k s slope : ℝ} {base v z : ℝ × ℝ}
    {P : JetBounds (Fin 3)} {O : JetBounds (Fin 2)}
    (hP : let Q := rayChartPolynomial rho k s slope v z
      P.Encloses ((spatialExpression rho k base).2.1.series.subst
        (fun i => (retainSpatialOffset Q i : MvPowerSeries (Fin 3) ℝ))) 4)
    (hO : O.Encloses (rayOffset rho k s slope : BiSeries) 3) :
    (reducedRayMixedBounds P O).Encloses
      (rayMixedPolynomial rho k s slope base v z : BiSeries) 3 := by
  let Q := rayChartPolynomial rho k s slope v z
  have hJ := restoredOffsetBounds_sound (v := v) (z := z) hO
  have hB := JetBounds.spatialAverage_sound (coordinates := spatialChartCoordinates)
    (by decide) (by decide) (JetBounds.pderiv_sound hP 2)
    hJ (restoredSpatialOffset_has_zero_constants rho k s slope v z) 2 1 0
  have hEq := reducedRayMixed_truncation rho k s slope base v z
  have hCoeff (m : Fin 2 →₀ ℕ) (hm : m.degree < 3) := congrArg
    (fun t : BiPolynomial => t.coeff m) hEq
  intro m hm
  have h := hCoeff m hm
  simp only [coeff_truncTotal _ hm] at h
  rw [h]
  simpa only [reducedRayMixedBounds, Rat.cast_one, Rat.cast_zero] using hB m hm


end NymanTaylor
