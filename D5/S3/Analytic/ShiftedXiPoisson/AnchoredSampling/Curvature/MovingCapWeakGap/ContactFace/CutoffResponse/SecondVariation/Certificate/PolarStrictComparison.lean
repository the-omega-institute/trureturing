/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarStrictComparison
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Polar Strict Comparison for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeChecks000
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeChecks001
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeChecks010
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeChecks011
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeChecks100
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeChecks101
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeChecks110
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeChecks111

namespace NymanTaylor.NodeCertificate

def nodeBounds (small horizontal vertical shorter : Bool) : Bounds :=
  let pair := match small, horizontal, vertical with
    | false, false, false => (Bounds000.node0, Bounds000.node1)
    | false, false, true => (Bounds001.node0, Bounds001.node1)
    | false, true, false => (Bounds010.node0, Bounds010.node1)
    | false, true, true => (Bounds011.node0, Bounds011.node1)
    | true, false, false => (Bounds100.node0, Bounds100.node1)
    | true, false, true => (Bounds101.node0, Bounds101.node1)
    | true, true, false => (Bounds110.node0, Bounds110.node1)
    | true, true, true => (Bounds111.node0, Bounds111.node1)
  if shorter then pair.2 else pair.1

theorem finalBounds_refine :
    ((finalBounds nodeBounds).dyadic 24).refines ⟨95.60426,95.60429⟩ = true := by
  decide +kernel

end NymanTaylor.NodeCertificate
