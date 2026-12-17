/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/NodeOutput000
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarVerifiedInterval.cancelling_coefficient_interval
   digest: Node Output000 for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeChecks000
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.QuadratureNodes.Node0000.Replay
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.QuadratureNodes.Node0001.Replay

open Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap

namespace NymanTaylor.NodeCertificate.Bounds000
open PolarRootBounds (ruleDirection radialNode)

private theorem E0_shape (rho k : ℝ) :
    let v := ruleDirection rho false false false
    let p := (√(contactLevel rho)*radialNode false) • v
    let env := NodeReplayShape.nodeEnv rho k (contactSlope rho k) (cancellingSlope rho k) p v
    NodeReplay0000.term899 env =
      (rayExpression rho k (contactSlope rho k) (cancellingSlope rho k) p v 0).1 := by
  intro v p env
  have hShape : NodeReplay0000.term899 env = NodeReplayShape.term899 env := rfl
  have hReadout := NodeReplayShape.trace_shape rho k (contactSlope rho k) (cancellingSlope rho k) p v
  exact hShape.trans (congrArg (·.1) hReadout)

private theorem C0_shape (rho k : ℝ) :
    let v := ruleDirection rho false false false
    let p := (√(contactLevel rho)*radialNode false) • v
    let env := NodeReplayShape.nodeEnv rho k (contactSlope rho k) (cancellingSlope rho k) p v
    NodeReplay0000.term910 env =
      (rayExpression rho k (contactSlope rho k) (cancellingSlope rho k) p v 0).2.1 := by
  intro v p env
  have hShape : NodeReplay0000.term910 env = NodeReplayShape.term910 env := rfl
  have hReadout := NodeReplayShape.trace_shape rho k (contactSlope rho k) (cancellingSlope rho k) p v
  exact hShape.trans (congrArg (·.2.1) hReadout)

private theorem G0_shape (rho k : ℝ) :
    let v := ruleDirection rho false false false
    let p := (√(contactLevel rho)*radialNode false) • v
    let env := NodeReplayShape.nodeEnv rho k (contactSlope rho k) (cancellingSlope rho k) p v
    NodeReplay0000.term917 env =
      (rayExpression rho k (contactSlope rho k) (cancellingSlope rho k) p v 0).2.2 := by
  intro v p env
  have hShape : NodeReplay0000.term917 env = NodeReplayShape.term917 env := rfl
  have hReadout := NodeReplayShape.trace_shape rho k (contactSlope rho k) (cancellingSlope rho k) p v
  exact hShape.trans (congrArg (·.2.2) hReadout)

private theorem trace0_checked {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let s := contactSlope rho k
    let raySlope := cancellingSlope rho k
    let v := ruleDirection rho false false false
    let p := (√(contactLevel rho)*radialNode false) • v
    (table0_899).Encloses (rayExpression rho k s raySlope p v 0).1.series 5 ∧
      (table0_910).Encloses (rayExpression rho k s raySlope p v 0).2.1.series 5 ∧
      (table0_917).Encloses (rayExpression rho k s raySlope p v 0).2.2.series 5 := by
  intro s raySlope v p
  let env := NodeReplayShape.nodeEnv rho k s raySlope p v
  have hInputs : NodeReplay0000.Inputs env := by
    intro key hKey
    have hMem : key ∈ inputKeys := hKey
    exact jetTableRefines_sound (inputIntervals_sound hRoot hk false false false false key hMem)
      (inputs0_check key hMem)

  have hE := NodeReplay0000.bound899 env hInputs
  rw [E0_shape rho k] at hE
  have hC := NodeReplay0000.bound910 env hInputs
  rw [C0_shape rho k] at hC
  have hG := NodeReplay0000.bound917 env hInputs
  rw [G0_shape rho k] at hG
  exact ⟨hE, hC, hG⟩

private theorem C1_shape (rho k : ℝ) :
    let v := ruleDirection rho false false false
    let p := (√(contactLevel rho)*radialNode true) • v
    let env := NodeReplayShape.nodeEnv rho k (contactSlope rho k) (cancellingSlope rho k) p v
    NodeReplay0001.term910 env =
      (rayExpression rho k (contactSlope rho k) (cancellingSlope rho k) p v 0).2.1 := by
  intro v p env
  have hShape : NodeReplay0001.term910 env = NodeReplayShape.term910 env := rfl
  have hReadout := NodeReplayShape.trace_shape rho k (contactSlope rho k) (cancellingSlope rho k) p v
  exact hShape.trans (congrArg (·.2.1) hReadout)

private theorem G1_shape (rho k : ℝ) :
    let v := ruleDirection rho false false false
    let p := (√(contactLevel rho)*radialNode true) • v
    let env := NodeReplayShape.nodeEnv rho k (contactSlope rho k) (cancellingSlope rho k) p v
    NodeReplay0001.term917 env =
      (rayExpression rho k (contactSlope rho k) (cancellingSlope rho k) p v 0).2.2 := by
  intro v p env
  have hShape : NodeReplay0001.term917 env = NodeReplayShape.term917 env := rfl
  have hReadout := NodeReplayShape.trace_shape rho k (contactSlope rho k) (cancellingSlope rho k) p v
  exact hShape.trans (congrArg (·.2.2) hReadout)

private theorem trace1_checked {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)) :
    let s := contactSlope rho k
    let raySlope := cancellingSlope rho k
    let v := ruleDirection rho false false false
    let p := (√(contactLevel rho)*radialNode true) • v
    (table1_910).Encloses (rayExpression rho k s raySlope p v 0).2.1.series 5 ∧
      (table1_917).Encloses (rayExpression rho k s raySlope p v 0).2.2.series 5 := by
  intro s raySlope v p
  let env := NodeReplayShape.nodeEnv rho k s raySlope p v
  have hInputs : NodeReplay0001.Inputs env := by
    intro key hKey
    have hMem : key ∈ inputKeys := hKey
    exact jetTableRefines_sound (inputIntervals_sound hRoot hk false false false true key hMem)
      (inputs1_check key hMem)

  have hC := NodeReplay0001.bound910 env hInputs
  rw [C1_shape rho k] at hC
  have hG := NodeReplay0001.bound917 env hInputs
  rw [G1_shape rho k] at hG
  exact ⟨hC, hG⟩

theorem bounds_checked {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (shorter : Bool) :
    ((if shorter then node1 else node0)).Holds
      (nodeCoefficientInDirection rho k (contactSlope rho k) (cancellingSlope rho k)
        (ruleDirection rho false false false) √(1/3) (radialNode shorter)) := by
  obtain ⟨hE,hC₀,hG₀⟩ := trace0_checked hRoot hk
  cases shorter
  · exact Bounds.of_refines
      (coefficientBounds_sound hRoot hk false false false false cutoffSep weightSep0 hE hC₀ hG₀ hC₀ hG₀)
      coefficient0_check
  · obtain ⟨hC₁,hG₁⟩ := trace1_checked hRoot hk
    exact Bounds.of_refines
      (coefficientBounds_sound hRoot hk false false false true cutoffSep weightSep1 hE hC₀ hG₀ hC₁ hG₁)
      coefficient1_check

end NymanTaylor.NodeCertificate.Bounds000
