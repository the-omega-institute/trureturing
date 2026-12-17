/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/CertifiedFaceLevel
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Certified Face Level for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.FaceInputCertificate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.FaceCoefficients.Replay
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CertifiedStationaryTables

open Real MvPowerSeries
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open NymanTaylor.StationaryReplay
open NymanTaylor.PolarRootBounds (H D s slope parameters_enclosed)
open NymanTaylor.ProfileReplay (certifiedStationaryDepth)
open NymanTaylor.FaceReplayShape (faceEnv faceEnergy_shape)

namespace NymanTaylor

def cutoffOffsetBounds : JetBounds (Fin 2) :=
  rayOffsetBounds ![stage3Axis0,stage3Axis1] s slope

def faceEnergyInterval : JetBounds (Fin 2) :=
  reducedRayEnergyBounds FaceReplay.intervals899 cutoffOffsetBounds

def faceLevelInterval : JetBounds (Fin 2) :=
  faceLevelBounds H D (faceEnergyInterval.bivariateCoeff 1 0) (faceEnergyInterval.bivariateCoeff 2 0)
    (faceEnergyInterval.bivariateCoeff 1 1)

theorem cutoffOffsetBounds_certified {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    cutoffOffsetBounds.Encloses
      (rayOffset rho k (contactSlope rho k) (cancellingSlope rho k) : BiSeries) 3 := by
  obtain ⟨_,_,hs,hSlope⟩ := parameters_enclosed hRoot hk
  exact rayOffsetBounds_sound (certifiedStationaryDepth hRoot hk) hs hSlope

theorem faceEnergyInterval_certified {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    faceEnergyInterval.Encloses
      (facePolynomial rho k (contactSlope rho k) (cancellingSlope rho k) : BiSeries) 3 := by
  let s := contactSlope rho k
  let slope := cancellingSlope rho k
  let env := faceEnv rho k s slope
  have hInputs : FaceReplay.Inputs env :=
    faceInputs_certified hRoot hk (certifiedStationaryDepth hRoot hk)
  have hP := FaceReplay.bound899 env hInputs
  have hEq : FaceReplay.term899 env = FaceReplayShape.term899 env := rfl
  rw [hEq, faceEnergy_shape rho k s slope] at hP
  exact rayExpression_energy_bounds hP (cutoffOffsetBounds_certified hRoot hk)

theorem faceLevelInterval_certified {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    faceLevelInterval.Encloses (faceLevelSeries rho k (contactSlope rho k) (cancellingSlope rho k)) 3 := by
  obtain ⟨hH,hD,_,_⟩ := parameters_enclosed hRoot hk
  have hE := faceEnergyInterval_certified hRoot hk
  have he (i j : ℕ) (h : i+j < 3) : (faceEnergyInterval.bivariateCoeff i j).Holds
      (faceCoefficient rho k (contactSlope rho k) (cancellingSlope rho k) i j) := by
    simpa [faceCoefficient, MvPolynomial.coeff_coe] using JetBounds.bivariateCoeff_sound hE h
  exact faceLevelBounds_sound hH hD (he 1 0 (by decide)) (he 2 0 (by decide)) (he 1 1 (by decide))
    (by decide +kernel) (by decide +kernel)


end NymanTaylor
