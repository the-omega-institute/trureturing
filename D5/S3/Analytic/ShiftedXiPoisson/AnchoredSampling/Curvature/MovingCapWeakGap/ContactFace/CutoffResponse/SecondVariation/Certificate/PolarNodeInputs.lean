/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarNodeInputs
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Polar Node Inputs for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.PolarRootBounds

open Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial FixedCapWeakGap
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

namespace NymanTaylor
namespace PolarRootBounds

def angularAbscissa (small reflected : Bool) : Bounds :=
  let x := if small then xSmall else xLarge
  if reflected then (constantBounds 0).sub x else x

def angularSine (small reflected : Bool) : Bounds :=
  let w := if small then sinSmall else sinLarge
  if reflected then (constantBounds 0).sub w else w

def signedAngularDirection (small horizontal vertical : Bool) : Bounds × Bounds :=
  ((angularAbscissa small horizontal).div sqrtH,(angularSine small vertical).div sqrtD)

theorem signedAngularDirection_enclosed {rho k : ℝ} (hRoot : anchorRadialNumerator rho = 0)
    (hk : k = (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹))
    (small horizontal vertical : Bool) :
    let G := signedAngularDirection small horizontal vertical
    let q := if small then smallNodeSquared else largeNodeSquared
    let x := √q
    let w := √(1-x^2)
    let u := (if horizontal then -x else x)/√(5*anchorScaleCoefficient rho 1)
    let v := (if vertical then -w else w)/√(radialCoefficient rho rho 1)
    G.1.Holds u ∧ G.2.Holds v := by
  obtain ⟨_,_,hH,hD,_⟩ := geometric_constants_enclosed hRoot hk
  obtain ⟨hxS,hxL,hwS,hwL,_,_,_⟩ := angular_nodes_enclosed
  have hX :
      (angularAbscissa small horizontal).Holds
        (if horizontal then -√(if small then smallNodeSquared else largeNodeSquared)
        else √(if small then smallNodeSquared else largeNodeSquared)) := by
    cases small <;> cases horizontal
    · exact hxL
    · simpa [angularAbscissa,angularSine,Rat.cast_zero,zero_sub] using
        Bounds.sub_sound (constantBounds_sound 0) hxL
    · exact hxS
    · simpa [angularAbscissa,angularSine,Rat.cast_zero,zero_sub] using
        Bounds.sub_sound (constantBounds_sound 0) hxS
  have hY :
      (angularSine small vertical).Holds
        (if vertical then -√(1-(√(if small then smallNodeSquared else largeNodeSquared))^2)
         else √(1-(√(if small then smallNodeSquared else largeNodeSquared))^2)) := by
    cases small <;> cases vertical
    · exact hwL
    · simpa [angularAbscissa,angularSine,Rat.cast_zero,zero_sub] using
        Bounds.sub_sound (constantBounds_sound 0) hwL
    · exact hwS
    · simpa [angularAbscissa,angularSine,Rat.cast_zero,zero_sub] using
        Bounds.sub_sound (constantBounds_sound 0) hwS
  exact ⟨Bounds.div_sound hX hH (by decide +kernel), Bounds.div_sound hY hD (by decide +kernel)⟩


end PolarRootBounds
end NymanTaylor
