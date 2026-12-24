/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/CertifiedAngularSum
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Certified Angular Sum for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.PolarNodeCoordinates

open Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

namespace NymanTaylor.NodeCertificate
open PolarRootBounds (ruleDirection radialNode sinSmall sinLarge wSmall wLarge angular_nodes_enclosed)

def reflectedBounds (node : Bool → Bool → Bool → Bool → Bounds) (small horizontal : Bool) : Bounds :=
  reflectedNodeBounds
    (pairNodeBounds (node small horizontal false true) (node small horizontal false false))
    (pairNodeBounds (node small horizontal true true) (node small horizontal true false))
    (if small then sinSmall else sinLarge)

def finalBounds (node : Bool → Bool → Bool → Bool → Bounds) : Bounds :=
  angularSumBounds (reflectedBounds node true true) (reflectedBounds node true false)
    (reflectedBounds node false true) (reflectedBounds node false false) wSmall wLarge

theorem finalBounds_sound {rho k : ℝ} {node : Bool → Bool → Bool → Bool → Bounds}
    (hNode : ∀ small horizontal vertical shorter,
      (node small horizontal vertical shorter).Holds
        (nodeCoefficientInDirection rho k (contactSlope rho k) (cancellingSlope rho k)
          (ruleDirection rho small horizontal vertical) √(1/3) (radialNode shorter))) :
    (finalBounds node).Holds
      (reducedQuadraticCoefficient rho k (contactSlope rho k) (cancellingSlope rho k)) := by
  obtain ⟨_,_,hS,hL,hWs,hWl,_⟩ := angular_nodes_enclosed
  have hReflect (small horizontal : Bool) :
      let q := if small then smallNodeSquared else largeNodeSquared
      let c := if horizontal then -√q else √q
      (reflectedBounds node small horizontal).Holds
        (algebraicReflectedNode rho k (contactSlope rho k) (cancellingSlope rho k) c) := by
    intro q c
    have hSin (small : Bool) :
        (if small then sinSmall else sinLarge).Holds
          √(1-(√(if small then smallNodeSquared else largeNodeSquared))^2) := by
      cases small
      · exact hL
      · exact hS
    have hCosSq : c^2 = (√q)^2 := by cases horizontal <;> simp [c]
    have hSine : (if small then sinSmall else sinLarge).Holds √(1-c^2) := by
      rw [hCosSq]
      exact hSin small
    have hNonzero : (if small then sinSmall else sinLarge).avoidsZero = true := by
      cases small <;> decide +kernel
    have d (vertical : Bool) :
        ruleDirection rho small horizontal vertical =
          (c/√(5*anchorScaleCoefficient rho 1),
            if vertical then -(√(1-c^2)/√(radialCoefficient rho rho 1))
            else √(1-c^2)/√(radialCoefficient rho rho 1)) := by
      simp only [ruleDirection, q, c, hCosSq]
      cases vertical <;> simp [neg_div]
    have hP := hNode small horizontal false true
    have hQ := hNode small horizontal false false
    have hT := hNode small horizontal true true
    have hU := hNode small horizontal true false
    rw [d] at hP hQ hT hU
    simp only [radialNode, Bool.false_eq_true, ↓reduceIte] at hP hQ hT hU
    exact reflectedNodeBounds_sound hP hQ hT hU hSine hNonzero
  exact angularSumBounds_sound (hReflect true true) (hReflect true false)
    (hReflect false true) (hReflect false false) hWs hWl

end NymanTaylor.NodeCertificate
