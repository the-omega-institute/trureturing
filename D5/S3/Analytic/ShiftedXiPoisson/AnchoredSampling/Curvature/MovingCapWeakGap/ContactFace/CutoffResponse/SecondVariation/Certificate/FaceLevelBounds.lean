/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/FaceLevelBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Face Level Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.GapJetBounds
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.NodeTaylor

open Finset Finsupp MvPowerSeries
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapWeakGap

namespace NymanTaylor

def _root_.Bounds.div (I J : Bounds) : Bounds := I.mul J.inv

theorem _root_.Bounds.div_sound {I J : Bounds} {x y : ℝ} (hx : I.Holds x)
    (hy : J.Holds y) (h : J.avoidsZero = true) : (I.div J).Holds (x/y) := by
  rw [div_eq_mul_inv]
  exact Bounds.mul_sound hx (Bounds.inv_sound hy h)

def faceSecondBounds (H D a20 a11 : Bounds) : Bounds :=
  a20.sub ((a11.mul a11).div ((constantBounds 4).mul (H.add D)))

theorem faceSecondBounds_sound {rho k s slope : ℝ} {H D a20 a11 : Bounds}
    (hH : H.Holds (5*anchorScaleCoefficient rho 1))
    (hD : D.Holds (radialCoefficient rho rho 1))
    (h20 : a20.Holds (faceCoefficient rho k s slope 2 0))
    (h11 : a11.Holds (faceCoefficient rho k s slope 1 1))
    (hDen : ((constantBounds 4).mul (H.add D)).avoidsZero = true) :
    (faceSecondBounds H D a20 a11).Holds (faceValueQuadratic rho k s slope) := by
  have hSum := Bounds.mul_sound (constantBounds_sound 4) (Bounds.add_sound hH hD)
  have hBound := Bounds.sub_sound h20 (Bounds.div_sound (Bounds.mul_sound h11 h11) hSum hDen)
  simpa only [faceSecondBounds, faceValueQuadratic, Rat.cast_ofNat, pow_two] using hBound

def faceLevelBounds (H D a10 a20 a11 : Bounds) : JetBounds (Fin 2) :=
  let T := JetBounds.coordinate (0 : Fin 2)
  ((JetBounds.constant ((H.mul D).div (H.add D))).add (T.scale a10)).add
    ((T.pow 2).scale (faceSecondBounds H D a20 a11))

theorem faceLevelBounds_sound {rho k s slope : ℝ} {H D a10 a20 a11 : Bounds}
    (hH : H.Holds (5*anchorScaleCoefficient rho 1))
    (hD : D.Holds (radialCoefficient rho rho 1))
    (h10 : a10.Holds (faceCoefficient rho k s slope 1 0))
    (h20 : a20.Holds (faceCoefficient rho k s slope 2 0))
    (h11 : a11.Holds (faceCoefficient rho k s slope 1 1))
    (hSum : (H.add D).avoidsZero = true)
    (hDen : ((constantBounds 4).mul (H.add D)).avoidsZero = true) :
    (faceLevelBounds H D a10 a20 a11).Encloses (faceLevelSeries rho k s slope) 3 := by
  have hLevel : ((H.mul D).div (H.add D)).Holds (contactLevel rho) :=
    Bounds.div_sound (Bounds.mul_sound hH hD) (Bounds.add_sound hH hD) hSum
  have hTime := JetBounds.coordinate_sound (0 : Fin 2) 3
  exact JetBounds.add_sound
    (JetBounds.add_sound (JetBounds.constant_sound hLevel 3) (JetBounds.scale_sound h10 hTime))
    (JetBounds.scale_sound (faceSecondBounds_sound hH hD h20 h11 hDen) (JetBounds.pow_sound hTime 2))

end NymanTaylor
