/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/AngularSumBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Angular Sum Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.DirectionalNodeBounds

open Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapWeakGap
open MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Quadrature

namespace NymanTaylor

def pairNodeBounds (Q R : Bounds) : Bounds :=
  ((constantBounds (125/216)).mul Q).add ((constantBounds (1/8)).mul R)

theorem pairNodeBounds_sound {Q R : Bounds} {q r : ℝ}
    (hq : Q.Holds q) (hr : R.Holds r) :
    (pairNodeBounds Q R).Holds ((125/216)*q+(1/8)*r) := by
  have h := Bounds.add_sound (Bounds.mul_sound (constantBounds_sound (125/216)) hq)
    (Bounds.mul_sound (constantBounds_sound (1/8)) hr)
  simpa only [pairNodeBounds, Rat.cast_div, Rat.cast_ofNat, Rat.cast_one] using h

def reflectedNodeBounds (positive negative sinus : Bounds) : Bounds :=
  (positive.sub negative).div sinus

theorem reflectedNodeBounds_sound
    {rho k s slope c : ℝ}
    {P Q T U S : Bounds}
    (hP : P.Holds (nodeCoefficientInDirection rho k s slope
      (c/√(5*anchorScaleCoefficient rho 1),√(1-c^2)/√(radialCoefficient rho rho 1)) (√(1/3)) (3/5)))
    (hQ : Q.Holds (nodeCoefficientInDirection rho k s slope
      (c/√(5*anchorScaleCoefficient rho 1),√(1-c^2)/√(radialCoefficient rho rho 1)) (√(1/3)) 1))
    (hT : T.Holds (nodeCoefficientInDirection rho k s slope
      (c/√(5*anchorScaleCoefficient rho 1),-(√(1-c^2)/√(radialCoefficient rho rho 1))) (√(1/3)) (3/5)))
    (hU : U.Holds (nodeCoefficientInDirection rho k s slope
      (c/√(5*anchorScaleCoefficient rho 1),-(√(1-c^2)/√(radialCoefficient rho rho 1))) (√(1/3)) 1))
    (hS : S.Holds √(1-c^2)) (hNz : S.avoidsZero = true) :
    (reflectedNodeBounds (pairNodeBounds P Q) (pairNodeBounds T U) S).Holds
      (algebraicReflectedNode rho k s slope c) :=
  Bounds.div_sound (Bounds.sub_sound (pairNodeBounds_sound hP hQ) (pairNodeBounds_sound hT hU)) hS hNz

def angularSumBounds (sMinus sPlus lMinus lPlus sWeight lWeight : Bounds) : Bounds :=
  (sWeight.mul (sMinus.add sPlus)).add (lWeight.mul (lMinus.add lPlus))

theorem angularSumBounds_sound {rho k s slope : ℝ}
    {SM SP LM LP SW LW : Bounds}
    (hSM : SM.Holds (algebraicReflectedNode rho k s slope (-√smallNodeSquared)))
    (hSP : SP.Holds (algebraicReflectedNode rho k s slope √smallNodeSquared))
    (hLM : LM.Holds (algebraicReflectedNode rho k s slope (-√largeNodeSquared)))
    (hLP : LP.Holds (algebraicReflectedNode rho k s slope √largeNodeSquared))
    (hSW : SW.Holds smallWeight) (hLW : LW.Holds largeWeight) :
    (angularSumBounds SM SP LM LP SW LW).Holds (reducedQuadraticCoefficient rho k s slope) := by
  rw [reducedQuadraticCoefficient_eq_algebraic]
  exact Bounds.add_sound (Bounds.mul_sound hSW (Bounds.add_sound hSM hSP))
    (Bounds.mul_sound hLW (Bounds.add_sound hLM hLP))


end NymanTaylor
