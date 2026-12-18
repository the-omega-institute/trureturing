/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/RayChartInputBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Ray Chart Input Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.RayChartExpression

open MvPowerSeries
open NymanTaylor.RayChartExpression (T timeLinear timeQuadratic timeCubic)

namespace NymanTaylor
namespace RayChartExpression

private def tBounds : JetBounds (Fin 3) := JetBounds.coordinate 0

def depthBounds (I : JetBounds (Fin 2)) (L : Bounds) : JetBounds (Fin 3) :=
  ((tBounds.scale (rayDepthLinearBounds I L)).add
    ((tBounds.mul tBounds).scale (rayDepthQuadraticBounds I L))).add
    (((tBounds.mul tBounds).mul tBounds).scale (rayDepthCubicBounds I L))

theorem depthBounds_sound {I : Fin 2 → JetBounds (Fin 2)} {L : Bounds} {rho k slope : ℝ}
    (hI : DepthEnclosure I rho k) (hL : L.Holds slope) (i : Fin 2) :
    (depthBounds (I i) L).Encloses (depth rho k slope i).series 5 := by
  obtain ⟨h1,h2,h3⟩ := rayDepthScalarBounds_sound hI hL i
  have ht := JetBounds.coordinate_sound (0 : Fin 3) 5
  have ht2 := JetBounds.mul_sound ht ht
  have ht3 := JetBounds.mul_sound ht2 ht
  exact JetBounds.add_sound (JetBounds.add_sound (JetBounds.scale_sound h1 ht)
    (JetBounds.scale_sound h2 ht2)) (JetBounds.scale_sound h3 ht3)

def ratioBounds (I : Fin 2 → JetBounds (Fin 2)) (S L : Bounds) : JetBounds (Fin 3) :=
  (tBounds.scale (gapJetCoeff I 1 1)).add
    ((tBounds.mul tBounds).scale ((gapJetCoeff I 2 1).add ((L.add S).mul (gapJetCoeff I 1 2))))

theorem ratioBounds_sound {I : Fin 2 → JetBounds (Fin 2)} {S L : Bounds} {rho k s slope : ℝ}
    (hI : DepthEnclosure I rho k) (hS : S.Holds s) (hL : L.Holds slope) :
    (ratioBounds I S L).Encloses (ratio rho k s slope).series 5 := by
  have ht := JetBounds.coordinate_sound (0 : Fin 3) 5
  have h1 := gapJetCoeff_sound hI (a := 1) (b := 1) (by decide)
  have h2 := Bounds.add_sound (gapJetCoeff_sound hI (a := 2) (b := 1) (by decide))
    (Bounds.mul_sound (Bounds.add_sound hL hS) (gapJetCoeff_sound hI (a := 1) (b := 2) (by decide)))
  exact JetBounds.add_sound (JetBounds.scale_sound h1 ht) (JetBounds.scale_sound h2 (JetBounds.mul_sound ht ht))


end RayChartExpression
end NymanTaylor
