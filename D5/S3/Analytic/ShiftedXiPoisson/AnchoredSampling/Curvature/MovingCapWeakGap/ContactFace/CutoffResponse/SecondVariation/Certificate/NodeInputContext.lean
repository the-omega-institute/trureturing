/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/NodeInputContext
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Node Input Context for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.PolarNodeCoordinates
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.PolarNodeReplayShape
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.ProfileParameterReplay
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.RayChartInputBounds
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CertifiedStationaryTables

open Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open NymanTaylor.StationaryReplay
open NymanTaylor.PolarRootBounds
open NymanTaylor.ProfileReplay (certifiedStationaryDepth)

namespace NymanTaylor.NodeCertificate

def inputKeys : List String := ["rho","e","k","slope","depth0","depth1","ratio","base0",
  "direction0","ratio0","base1","direction1","ratio1"]

def inputIntervals (small horizontal vertical shorter : Bool) (key : String) : JetBounds (Fin 3) :=
  let depths : Fin 2 → JetBounds (Fin 2) := ![stage3Axis0,stage3Axis1]
  let dir := signedAngularDirection small horizontal vertical
  let base := baseBounds small horizontal vertical shorter
  match key with
  | "rho" => .constant ProfileParameterReplay.rhoInput
  | "e" => .constant ProfileParameterReplay.eInput
  | "k" => .constant ProfileParameterReplay.kInput
  | "slope" => .constant slope
  | "depth0" => RayChartExpression.depthBounds (depths 0) slope
  | "depth1" => RayChartExpression.depthBounds (depths 1) slope
  | "ratio" => RayChartExpression.ratioBounds depths s slope
  | "base0" => .constant base.1
  | "direction0" => .constant dir.1
  | "base1" => .constant base.2
  | "direction1" => .constant dir.2
  | _ => .constant (constantBounds 0)

theorem inputIntervals_sound {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (small horizontal vertical shorter : Bool) :
    let v := ruleDirection rho small horizontal vertical
    let base := (√(contactLevel rho)*radialNode shorter) • v
    let env := NodeReplayShape.nodeEnv rho k (contactSlope rho k) (cancellingSlope rho k) base v
    ∀ key ∈ inputKeys, (inputIntervals small horizontal vertical shorter key).Encloses (env key).series 5 := by
  intro v base env
  obtain ⟨hρ,hk',he⟩ := ProfileParameterReplay.profileCertifiedFromRoot hRoot hk
  obtain ⟨_,_,hs,hl⟩ := parameters_enclosed hRoot hk
  obtain ⟨hv₁,hv₂⟩ := signedAngularDirection_enclosed hRoot hk small horizontal vertical
  obtain ⟨hb₁,hb₂⟩ := baseBounds_sound hRoot hk small horizontal vertical shorter
  have hD := certifiedStationaryDepth hRoot hk
  have hDepth0 := RayChartExpression.depthBounds_sound hD hl 0
  have hDepth1 := RayChartExpression.depthBounds_sound hD hl 1
  have hRatio := RayChartExpression.ratioBounds_sound hD hs hl
  have hZero : (constantBounds 0).Holds (0:ℝ) := by simpa using constantBounds_sound 0
  intro key h
  simp only [inputKeys,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact JetBounds.constant_sound hρ 5
  · exact JetBounds.constant_sound he 5
  · exact JetBounds.constant_sound hk' 5
  · exact JetBounds.constant_sound hl 5
  · exact hDepth0
  · exact hDepth1
  · exact hRatio
  · exact JetBounds.constant_sound hb₁ 5
  · exact JetBounds.constant_sound hv₁ 5
  · exact JetBounds.constant_sound hZero 5
  · exact JetBounds.constant_sound hb₂ 5
  · exact JetBounds.constant_sound hv₂ 5
  · exact JetBounds.constant_sound hZero 5


end NymanTaylor.NodeCertificate
