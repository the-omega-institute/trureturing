/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/CertifiedPolarNode
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Certified Polar Node for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeInputContext
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.CertifiedFaceLevel

open Real Finsupp
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap

namespace NymanTaylor.NodeCertificate
open PolarRootBounds (radius beta ruleDirection radialNode radialNodeBounds radialNodeBounds_sound
  radialWeightBounds radialWeightBounds_sound geometric_constants_enclosed angular_nodes_enclosed)

private def energyBounds (E : JetBounds (Fin 3)) : JetBounds (Fin 2) :=
  reducedRayEnergyBounds E cutoffOffsetBounds

private def mixedBounds (C : JetBounds (Fin 3)) : JetBounds (Fin 2) :=
  reducedRayMixedBounds C cutoffOffsetBounds

private def separationBounds (G : JetBounds (Fin 3)) : JetBounds (Fin 2) :=
  reducedRaySeparationBounds G cutoffOffsetBounds

def coefficientBounds (shorter : Bool) (E C₀ G₀ C₁ G₁ : JetBounds (Fin 3)) : Bounds :=
  directionalNodeBounds (energyBounds E) (mixedBounds C₀) (separationBounds G₀)
    (mixedBounds C₁) (separationBounds G₁) faceLevelInterval radius beta
    (radialNodeBounds shorter) (radialWeightBounds shorter)

theorem coefficientBounds_sound {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (small horizontal vertical shorter : Bool)
    {E C₀ G₀ C₁ G₁ : JetBounds (Fin 3)}
    (hG₀ : (separationBounds G₀ 0).avoidsZero = true)
    (hG₁ : (radialScalingBounds (separationBounds G₁) (radialNodeBounds shorter) 0).avoidsZero = true) :
    let s := contactSlope rho k
    let raySlope := cancellingSlope rho k
    let v := ruleDirection rho small horizontal vertical
    let r := √(contactLevel rho)
    let w := radialNode shorter
    let cutoff := rayExpression rho k s raySlope ((r*radialNode false) • v) v 0
    let weight := rayExpression rho k s raySlope ((r*w) • v) v 0
    E.Encloses cutoff.1.series 5 →
    C₀.Encloses cutoff.2.1.series 5 →
    G₀.Encloses cutoff.2.2.series 5 →
    C₁.Encloses weight.2.1.series 5 →
    G₁.Encloses weight.2.2.series 5 →
    (coefficientBounds shorter E C₀ G₀ C₁ G₁).Holds
      (nodeCoefficientInDirection rho k s raySlope v √(1/3) w) := by
  intro s raySlope v r w cutoff weight hE hC₀ hSep₀ hC₁ hSep₁
  have hr : r * radialNode false = r := by simp [radialNode]
  simp only [cutoff, hr] at hE hC₀ hSep₀
  have hOffset := cutoffOffsetBounds_certified hRoot hk
  obtain ⟨_,hR,_,_,_⟩ := geometric_constants_enclosed hRoot hk
  obtain ⟨_,_,_,_,_,_,hBeta⟩ := angular_nodes_enclosed
  have hMixed₀ := rayExpression_mixed_bounds (fun m hm => hC₀ m (by omega)) hOffset
  have hMixed₁ := rayExpression_mixed_bounds (fun m hm => hC₁ m (by omega)) hOffset
  have hSep₀' := rayExpression_separation_bounds (fun m hm => hSep₀ m (by omega)) hOffset
  have hSep₁' := rayExpression_separation_bounds (fun m hm => hSep₁ m (by omega)) hOffset
  exact directionalNodeBounds_sound hR hBeta (radialNodeBounds_sound shorter)
    (radialWeightBounds_sound hRoot hk shorter) rfl (faceLevelInterval_certified hRoot hk)
    (by decide +kernel) hG₀ hG₁ (rayExpression_energy_bounds hE hOffset)
    hMixed₀ hSep₀' hMixed₁ hSep₁'


end NymanTaylor.NodeCertificate
