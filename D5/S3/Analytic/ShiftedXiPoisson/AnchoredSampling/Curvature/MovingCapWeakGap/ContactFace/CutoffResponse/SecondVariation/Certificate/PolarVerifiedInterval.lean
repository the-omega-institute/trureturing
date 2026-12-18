/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Polar Verified Interval for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeOutput000
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeOutput001
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeOutput010
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeOutput011
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeOutput100
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeOutput101
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeOutput110
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeOutput111
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.PolarStrictComparison

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap

namespace NymanTaylor.NodeCertificate

theorem cancelling_coefficient_interval {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    (Bounds.mk 95.60426 95.60429).Holds
      (reducedQuadraticCoefficient rho k (contactSlope rho k) (cancellingSlope rho k)) := by
  have hNodes := finalBounds_sound (node := nodeBounds) (rho := rho) (k := k)
  refine Bounds.of_refines
    (Bounds.of_refines (hNodes ?_) (Bounds.dyadic_refines 24 _)) finalBounds_refine
  intro small horizontal vertical shorter
  cases small <;> cases horizontal <;> cases vertical

  · exact Bounds000.bounds_checked hRoot hk shorter
  · exact Bounds001.bounds_checked hRoot hk shorter
  · exact Bounds010.bounds_checked hRoot hk shorter
  · exact Bounds011.bounds_checked hRoot hk shorter
  · exact Bounds100.bounds_checked hRoot hk shorter
  · exact Bounds101.bounds_checked hRoot hk shorter
  · exact Bounds110.bounds_checked hRoot hk shorter
  · exact Bounds111.bounds_checked hRoot hk shorter

theorem cancelling_coefficient_strict {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let b := reducedQuadraticCoefficient rho k (contactSlope rho k) (cancellingSlope rho k)
    (95:ℝ) < b ∧ b < 96 := by
  intro b
  have h := cancelling_coefficient_interval hRoot hk
  have lo : (95:ℝ) < ((95.60426 : ℚ) : ℝ) := by norm_num
  have hi : (((95.60429 : ℚ) : ℝ)) < 96 := by norm_num
  exact ⟨lo.trans_le h.1,h.2.trans_lt hi⟩

end NymanTaylor.NodeCertificate
