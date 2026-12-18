/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/ReducedRayTaylor
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Reduced Ray Taylor for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.ReducedSpatialExpression

open Finsupp MvPowerSeries MvPolynomial

namespace NymanTaylor
noncomputable section

theorem polynomial_as_series_aeval {ι κ : Type*}
    (Q : ι → MvPolynomial κ ℝ) (P : MvPolynomial ι ℝ) :
    ((MvPolynomial.aeval Q P : MvPolynomial κ ℝ) : MvPowerSeries κ ℝ) =
      (P : MvPowerSeries ι ℝ).subst (fun i => (Q i : MvPowerSeries κ ℝ)) := by
  rw [subst_coe]
  change (MvPolynomial.coeToMvPowerSeries.algHom ℝ) (MvPolynomial.aeval Q P) = _
  rw [MvPolynomial.comp_aeval_apply]
  rfl

theorem retainedSpatialOffset_has_zero_constants
    (rho k s slope : ℝ) (v z : ℝ × ℝ) (i : Fin 7) :
    let Q := rayChartPolynomial rho k s slope v z
    ((retainSpatialOffset Q i : MvPolynomial (Fin 3) ℝ) : MvPowerSeries (Fin 3) ℝ).constantCoeff = 0 := by
  intro Q
  rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe]
  change (retainSpatialOffset Q i).constantCoeff = 0
  by_cases hi : i = 6
  · simp [retainSpatialOffset, hi]
  · simp only [retainSpatialOffset, ite_eq_right hi]
    have hz := rayChart_has_zero_constants rho k s slope v z i
    rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe] at hz
    change (Q i).constantCoeff = 0 at hz
    rw [← MvPolynomial.eval_zero, MvPolynomial.eval_rename, show (0 : Fin 3 → ℝ) ∘ Fin.castSucc =
      (0 : Fin 2 → ℝ) from rfl, MvPolynomial.eval_zero]
    exact hz

theorem restoredSpatialOffset_has_zero_constants
    (rho k s slope : ℝ) (v z : ℝ × ℝ) (i : Fin 3) :
    let Q := rayChartPolynomial rho k s slope v z
    (restoreSpatialOffset Q i : BiSeries).constantCoeff = 0 := by
  intro Q
  fin_cases i
  · simp [restoreSpatialOffset, MvPolynomial.coe_X]
  · simp [restoreSpatialOffset, MvPolynomial.coe_X]
  · exact rayChart_has_zero_constants rho k s slope v z 6

theorem reducedRayEnergy_truncation (rho k s slope : ℝ) (base v z : ℝ × ℝ) :
    let Q := rayChartPolynomial rho k s slope v z
    let q := fun i => (retainSpatialOffset Q i : MvPowerSeries (Fin 3) ℝ)
    let E := ((spatialExpression rho k base).1.series).subst q
    let A := spatialAveragePolynomial (2:Fin 3) 1 (-1)
      ((MvPowerSeries.pderiv 2 (MvPowerSeries.pderiv 2 E)).truncTotal 3) (restoreSpatialOffset Q)
    (rayEnergyPolynomial rho k s slope base v z : BiSeries).truncTotal 3 =
      (A : BiSeries).truncTotal 3 := by
  intro Q q E A
  let S := (spatialExpression rho k base).1.series
  let P := MvPolynomial.aeval (retainSpatialOffset Q) (S.truncTotal 5)
  have ht : (P : MvPowerSeries (Fin 3) ℝ).truncTotal 5 = E.truncTotal 5 := by
    unfold P E
    rw [polynomial_as_series_aeval]
    exact (truncTotal_subst_eq_truncTotal_truncTotal_subst (k := 5)
      (f := S) (retainedSpatialOffset_has_zero_constants rho k s slope v z)).symm
  rw [rayEnergyPolynomial_reduced]
  change (reducedRayEnergy P Q : BiSeries).truncTotal 3 = _
  unfold reducedRayEnergy A
  have h := truncTotal_spatialAverage_truncTotal (2:Fin 3) 1 (-1)
    ((P.pderiv 2).pderiv 2) (restoreSpatialOffset Q)
    (restoredSpatialOffset_has_zero_constants rho k s slope v z) 3
  simp only [Rat.cast_one, Rat.cast_neg] at h
  rw [h]
  have hd : (((P.pderiv 2).pderiv 2 : MvPolynomial (Fin 3) ℝ) : MvPowerSeries (Fin 3) ℝ).truncTotal 3 =
      (MvPowerSeries.pderiv 2 (MvPowerSeries.pderiv 2 E)).truncTotal 3 := by
    rw [← MvPowerSeries.pderiv_coe, ← MvPowerSeries.pderiv_coe,
      ← pderiv_truncTotal (n := 3), ← pderiv_truncTotal (n := 4), ht,
      pderiv_truncTotal (n := 4), pderiv_truncTotal (n := 3)]
  rw [hd]

theorem reducedRayMixed_truncation (rho k s slope : ℝ) (base v z : ℝ × ℝ) :
    let Q := rayChartPolynomial rho k s slope v z
    let q := fun i => (retainSpatialOffset Q i : MvPowerSeries (Fin 3) ℝ)
    let E := ((spatialExpression rho k base).2.1.series).subst q
    let A := spatialAveragePolynomial (2:Fin 3) 1 0
      ((MvPowerSeries.pderiv 2 E).truncTotal 3) (restoreSpatialOffset Q)
    (rayMixedPolynomial rho k s slope base v z : BiSeries).truncTotal 3 =
      (A : BiSeries).truncTotal 3 := by
  intro Q q E A
  let S := (spatialExpression rho k base).2.1.series
  let P := MvPolynomial.aeval (retainSpatialOffset Q) (S.truncTotal 4)
  have ht : (P : MvPowerSeries (Fin 3) ℝ).truncTotal 4 = E.truncTotal 4 := by
    unfold P E
    rw [polynomial_as_series_aeval]
    exact (truncTotal_subst_eq_truncTotal_truncTotal_subst (k := 4)
      (f := S) (retainedSpatialOffset_has_zero_constants rho k s slope v z)).symm
  rw [rayMixedPolynomial_reduced]
  change (reducedRayMixed P Q : BiSeries).truncTotal 3 = _
  unfold reducedRayMixed A
  have h := truncTotal_spatialAverage_truncTotal (2:Fin 3) 1 0
    (P.pderiv 2) (restoreSpatialOffset Q)
    (restoredSpatialOffset_has_zero_constants rho k s slope v z) 3
  simp only [Rat.cast_one, Rat.cast_zero] at h
  rw [h]
  have hd : ((P.pderiv 2 : MvPolynomial (Fin 3) ℝ) : MvPowerSeries (Fin 3) ℝ).truncTotal 3 =
      (MvPowerSeries.pderiv 2 E).truncTotal 3 := by
    rw [← MvPowerSeries.pderiv_coe, ← pderiv_truncTotal (n := 3), ht,
      pderiv_truncTotal (n := 3)]
  rw [hd]


end
end NymanTaylor
