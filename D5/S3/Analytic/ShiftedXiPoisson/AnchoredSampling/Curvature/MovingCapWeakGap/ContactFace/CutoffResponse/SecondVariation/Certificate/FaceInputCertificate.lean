/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/FaceInputCertificate
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Face Input Certificate for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.FaceInputReplay
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.FaceJetDirectShape
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.PolarRootBounds
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.ProfileParameterReplay
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.StationaryReplayTables

open Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open NymanTaylor.StationaryReplay
open NymanTaylor.FaceInputReplay
open NymanTaylor.FaceReplayShape (faceEnv)
open NymanTaylor.PolarRootBounds (parameters_enclosed geometric_constants_enclosed)

namespace NymanTaylor

theorem faceInputs_certified {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hK : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (hDepth : DepthEnclosure ![stage3Axis0,stage3Axis1] rho k) :
    Inputs (faceEnv rho k (contactSlope rho k) (cancellingSlope rho k)) := by
  obtain ⟨hr,hk,he⟩ := ProfileParameterReplay.profileCertifiedFromRoot hRoot hK
  obtain ⟨_,_,hs,hSlope⟩ := parameters_enclosed hRoot hK
  obtain ⟨_,_,_,_,hCenter⟩ := geometric_constants_enclosed hRoot hK
  have hRatio := RayChartExpression.ratioBounds_sound hDepth hs hSlope
  have hd0 := RayChartExpression.depthBounds_sound hDepth hSlope 0
  have hd1 := RayChartExpression.depthBounds_sound hDepth hSlope 1
  have hCenter' : ((PolarRootBounds.center).sub (constantBounds 1)).Holds (faceCenter rho-1) := by
    simpa only [Rat.cast_one] using Bounds.sub_sound hCenter (constantBounds_sound 1)
  have hZero : (constantBounds 0).Holds (0:ℝ) := by simpa using constantBounds_sound 0
  have hOne : (constantBounds 1).Holds (1:ℝ) := by simpa using constantBounds_sound 1
  have hMinus : (constantBounds (-1)).Holds (-1:ℝ) := by simpa using constantBounds_sound (-1)
  intro key hKey
  simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at hKey
  rcases hKey with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact jetTableRefines_sound (JetBounds.constant_sound hr 5) (by decide +kernel)
  · exact jetTableRefines_sound (JetBounds.constant_sound he 5) (by decide +kernel)
  · exact jetTableRefines_sound (JetBounds.constant_sound hk 5) (by decide +kernel)
  · exact jetTableRefines_sound (JetBounds.constant_sound hSlope 5) (by decide +kernel)
  · exact jetTableRefines_sound hd0 (by decide +kernel)
  · exact jetTableRefines_sound hd1 (by decide +kernel)
  · exact jetTableRefines_sound hRatio (by decide +kernel)
  · exact jetTableRefines_sound (JetBounds.constant_sound hCenter 5) (by decide +kernel)
  · exact jetTableRefines_sound (JetBounds.constant_sound hOne 5) (by decide +kernel)
  · exact jetTableRefines_sound (JetBounds.constant_sound hZero 5) (by decide +kernel)
  · exact jetTableRefines_sound (JetBounds.constant_sound hCenter' 5) (by decide +kernel)
  · exact jetTableRefines_sound (JetBounds.constant_sound hOne 5) (by decide +kernel)
  · exact jetTableRefines_sound (JetBounds.constant_sound hMinus 5) (by decide +kernel)


end NymanTaylor
