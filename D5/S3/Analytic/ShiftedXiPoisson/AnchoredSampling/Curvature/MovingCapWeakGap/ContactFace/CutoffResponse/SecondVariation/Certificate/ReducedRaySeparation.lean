/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/ReducedRaySeparation
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Reduced Ray Separation for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.RayExpressionReadout

open Finset Finsupp MvPowerSeries MvPolynomial
open NymanTaylor (polynomial_as_series_aeval)

namespace NymanTaylor
noncomputable section

private theorem restore_aeval_retain (Q : Fin 7 → BiPolynomial) (i : Fin 7) :
    MvPolynomial.aeval (restoreSpatialOffset Q) (retainSpatialOffset Q i) = Q i := by
  by_cases hi : i = 6
  · subst i
    simp [retainSpatialOffset, restoreSpatialOffset]
  · rw [retainSpatialOffset, ite_eq_right hi, MvPolynomial.aeval_rename]
    have h : (restoreSpatialOffset Q) ∘ (Fin.castSucc : Fin 2 → Fin 3) =
        (MvPolynomial.X : Fin 2 → BiPolynomial) := by
      funext j
      fin_cases j <;> rfl
    rw [h, MvPolynomial.aeval_X_left_apply]

theorem reducedRaySeparation_truncation (rho k s slope : ℝ) (base v z : ℝ × ℝ) :
    let Q := rayChartPolynomial rho k s slope v z
    let E := (rayExpression rho k s slope base v z).2.2.series
    let S := E.subst (fun i => (restoreSpatialOffset Q i : BiSeries))
    (raySeparationPolynomial rho k s slope base v z : BiSeries).truncTotal 3 = S.truncTotal 3 := by
  intro Q E S
  let P := (spatialExpression rho k base).2.2.series
  let q (i : Fin 7) := (retainSpatialOffset Q i : MvPowerSeries (Fin 3) ℝ)
  let o (i : Fin 3) := (restoreSpatialOffset Q i : BiSeries)
  have hq := hasSubst_of_constantCoeff_zero (a := q)
    (retainedSpatialOffset_has_zero_constants rho k s slope v z)
  have ho := hasSubst_of_constantCoeff_zero (a := o)
    (restoredSpatialOffset_has_zero_constants rho k s slope v z)
  have hE : E = P.subst q := by
    unfold E rayExpression
    rw [TaylorExpressionSubstitution.series_replace _ (RayChartExpression.values_evalZero rho k s slope v z)]
    simp only [RayChartExpression.values_series, q, Q, P]
  have hComp (i : Fin 7) : (q i).subst o = (Q i : BiSeries) := by
    unfold q
    rw [← polynomial_as_series_aeval, restore_aeval_retain]
  have hDone : S = P.subst (fun i => (Q i : BiSeries)) := by
    unfold S
    rw [hE, subst_comp_subst_apply hq ho]
    simpa only [hComp]
  rw [hDone]
  unfold raySeparationPolynomial
  rw [← MvPolynomial.aeval_eq_bind₁, polynomial_as_series_aeval]
  exact (truncTotal_subst_eq_truncTotal_truncTotal_subst (k := 3)
    (f := P) (rayChart_has_zero_constants rho k s slope v z)).symm

def reducedRaySeparationBounds (P : JetBounds (Fin 3)) (O : JetBounds (Fin 2)) :
    JetBounds (Fin 2) :=
  JetBounds.substitute [0,1,2] P (restoredOffsetBounds O) 3

open NymanTaylor (restoredOffsetBounds_sound)

theorem rayExpression_separation_bounds {rho k s slope : ℝ} {base v z : ℝ × ℝ}
    {P : JetBounds (Fin 3)} {O : JetBounds (Fin 2)}
    (hP : P.Encloses (rayExpression rho k s slope base v z).2.2.series 3)
    (hO : O.Encloses (rayOffset rho k s slope : BiSeries) 3) :
    (reducedRaySeparationBounds P O).Encloses
      (raySeparationPolynomial rho k s slope base v z : BiSeries) 3 := by
  let Q := rayChartPolynomial rho k s slope v z
  have hJ := restoredOffsetBounds_sound (v := v) (z := z) hO
  have hB := JetBounds.substitute_sound (coordinates := [0,1,2]) (by decide) (by decide)
    hP hJ (restoredSpatialOffset_has_zero_constants rho k s slope v z)
  have hEq := reducedRaySeparation_truncation rho k s slope base v z
  intro m hm
  have h := congrArg (fun t : BiPolynomial => t.coeff m) hEq
  simp only [coeff_truncTotal _ hm] at h
  rw [h]
  exact hB m hm


end
end NymanTaylor
