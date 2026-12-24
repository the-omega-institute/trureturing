/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/NodeChecks101
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Node Checks101 for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.QuadratureNodes.Node1011.Replay
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.QuadratureNodes.Node1010.Replay
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CertifiedPolarNode
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CertifiedAngularSum
open NymanTaylor NymanTaylor.PolarRootBounds Finsupp
namespace NymanTaylor.NodeCertificate.Bounds101
abbrev table0_899 := NodeReplay1010.intervals899
abbrev table0_910 := NodeReplay1010.intervals910
abbrev table0_917 := NodeReplay1010.intervals917
abbrev inputTable0 := NodeReplay1010.inputTable

theorem inputs0_check (key : String) (h : key ∈ inputKeys) :
    jetTableRefines 5 (inputIntervals true false true false key) (inputTable0 key) = true := by
  simp only [inputKeys,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


def node0 : Bounds := ⟨(105769580/1000000), (105769583/1000000)⟩

theorem weightSep0 :
    (radialScalingBounds (reducedRaySeparationBounds table0_917 cutoffOffsetBounds)
      (radialNodeBounds false) 0).avoidsZero = true := by
  decide +kernel

theorem coefficient0_check :
    (coefficientBounds false table0_899 table0_910 table0_917
      table0_910 table0_917).refines node0 = true := by
  decide +kernel


abbrev table1_910 := NodeReplay1011.intervals910
abbrev table1_917 := NodeReplay1011.intervals917
abbrev inputTable1 := NodeReplay1011.inputTable

theorem inputs1_check (key : String) (h : key ∈ inputKeys) :
    jetTableRefines 5 (inputIntervals true false true true key) (inputTable1 key) = true := by
  simp only [inputKeys,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel


def node1 : Bounds := ⟨(22163039/1000000), (22163042/1000000)⟩

theorem weightSep1 :
    (radialScalingBounds (reducedRaySeparationBounds table1_917 cutoffOffsetBounds)
      (radialNodeBounds true) 0).avoidsZero = true := by
  decide +kernel

theorem coefficient1_check :
    (coefficientBounds true table0_899 table0_910 table0_917
      table1_910 table1_917).refines node1 = true := by
  decide +kernel



theorem cutoffSep :
    (reducedRaySeparationBounds table0_917 cutoffOffsetBounds 0).avoidsZero = true := by
  decide +kernel


end NymanTaylor.NodeCertificate.Bounds101
