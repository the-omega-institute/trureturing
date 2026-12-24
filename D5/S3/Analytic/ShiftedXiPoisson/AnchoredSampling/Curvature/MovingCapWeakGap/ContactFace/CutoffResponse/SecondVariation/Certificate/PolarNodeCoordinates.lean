/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarNodeCoordinates
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Polar Node Coordinates for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.PolarNodeInputs

open Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

namespace NymanTaylor.PolarRootBounds
noncomputable section

def ruleDirection (rho : ℝ) (small horizontal vertical : Bool) : ℝ × ℝ :=
  let q := if small then smallNodeSquared else largeNodeSquared
  let x := √q
  let w := √(1-x^2)
  ((if horizontal then -x else x)/√(5*anchorScaleCoefficient rho 1),
    (if vertical then -w else w)/√(radialCoefficient rho rho 1))

def radialNode (shorter : Bool) : ℝ := if shorter then 3/5 else 1

def radialNodeBounds (shorter : Bool) : Bounds := constantBounds (if shorter then 3/5 else 1)

theorem radialNodeBounds_sound (shorter : Bool) :
    (radialNodeBounds shorter).Holds (radialNode shorter) := by
  cases shorter <;> norm_num [radialNodeBounds, radialNode, constantBounds, Bounds.Holds]

def baseBounds (small horizontal vertical shorter : Bool) : Bounds × Bounds :=
  let r := radius.mul (radialNodeBounds shorter)
  let v := signedAngularDirection small horizontal vertical
  (r.mul v.1,r.mul v.2)

theorem baseBounds_sound {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (small horizontal vertical shorter : Bool) :
    let v := ruleDirection rho small horizontal vertical
    let p := (√(contactLevel rho)*radialNode shorter) • v
    let B := baseBounds small horizontal vertical shorter
    B.1.Holds p.1 ∧ B.2.Holds p.2 := by
  intro v p B
  obtain ⟨_,hR,_,_,_⟩ := geometric_constants_enclosed hRoot hk
  obtain ⟨hX,hY⟩ := signedAngularDirection_enclosed hRoot hk small horizontal vertical
  have hN := radialNodeBounds_sound shorter
  exact ⟨Bounds.mul_sound (Bounds.mul_sound hR hN) hX,
    Bounds.mul_sound (Bounds.mul_sound hR hN) hY⟩

def radialWeightBounds (shorter : Bool) : Bounds :=
  ((constantBounds 4).mul (radialNodeBounds shorter)).div (sqrtH.mul sqrtD)

theorem radialWeightBounds_sound {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (shorter : Bool) :
    (radialWeightBounds shorter).Holds
      (4*radialNode shorter/(√(5*anchorScaleCoefficient rho 1)*√(radialCoefficient rho rho 1))) := by
  obtain ⟨_,_,hH,hD,_⟩ := geometric_constants_enclosed hRoot hk
  have h := Bounds.div_sound (Bounds.mul_sound (constantBounds_sound 4) (radialNodeBounds_sound shorter))
    (Bounds.mul_sound hH hD) (by decide +kernel)
  simpa only [radialWeightBounds,Rat.cast_ofNat] using h


end
end NymanTaylor.PolarRootBounds
