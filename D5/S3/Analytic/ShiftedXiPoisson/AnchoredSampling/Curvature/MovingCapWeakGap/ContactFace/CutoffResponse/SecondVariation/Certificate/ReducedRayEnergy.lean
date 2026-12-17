/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/ReducedRayEnergy
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Reduced Ray Energy for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.SpatialAverageTruncation

open MvPolynomial

namespace NymanTaylor
noncomputable section

def reducedRayEnergy (P : MvPolynomial (Fin 3) ℝ) (Q : Fin 7 → BiPolynomial) : BiPolynomial :=
  spatialAveragePolynomial (2:Fin 3) 1 (-1) ((P.pderiv 2).pderiv 2) (restoreSpatialOffset Q)

def reducedRayMixed (P : MvPolynomial (Fin 3) ℝ) (Q : Fin 7 → BiPolynomial) : BiPolynomial :=
  spatialAveragePolynomial (2:Fin 3) 1 0 (P.pderiv 2) (restoreSpatialOffset Q)

theorem rayEnergyPolynomial_reduced (rho k s slope : ℝ) (base v z : ℝ × ℝ) :
    let Q := rayChartPolynomial rho k s slope v z
    let P := (spatialExpression rho k base).1.series
    rayEnergyPolynomial rho k s slope base v z =
      reducedRayEnergy (aeval (retainSpatialOffset Q) (P.truncTotal 5)) Q := by
  intro Q P
  unfold reducedRayEnergy
  rw [pderiv_twice_retainSpatialOffset]
  rw [pderiv_truncTotal (n := 4), pderiv_truncTotal (n := 3)]
  exact spatialAverage_retainSpatialOffset _ Q 1 (-1)

theorem rayMixedPolynomial_reduced (rho k s slope : ℝ) (base v z : ℝ × ℝ) :
    let Q := rayChartPolynomial rho k s slope v z
    let P := (spatialExpression rho k base).2.1.series
    rayMixedPolynomial rho k s slope base v z =
      reducedRayMixed (aeval (retainSpatialOffset Q) (P.truncTotal 4)) Q := by
  intro Q P
  unfold reducedRayMixed
  rw [pderiv_retainSpatialOffset, pderiv_truncTotal (n := 3)]
  exact spatialAverage_retainSpatialOffset _ Q 1 0


end
end NymanTaylor
