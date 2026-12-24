/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/PolarJetArithmetic
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Polar Jet Arithmetic for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.NodeJetBounds

open Finset Finsupp MvPowerSeries Real
open NymanTaylor (binomialCoefficientBounds_sound)

namespace NymanTaylor

def polarCutoffBounds (A B : JetBounds (Fin 2)) (c g beta : Bounds) : JetBounds (Fin 2) :=
  let q := ((c.mul c).div g).mul ((constantBounds 1).sub (beta.mul beta))
  (A.sub ((JetBounds.coordinate (0 : Fin 2)).pow 2 |>.scale q)).sub B

theorem polarCutoffBounds_sound {A B : BiSeries} {AI BI : JetBounds (Fin 2)}
    {c g beta : ℝ} {CI GI Beta : Bounds}
    (hA : AI.Encloses A 3) (hB : BI.Encloses B 3)
    (hc : CI.Holds c) (hg : GI.Holds g) (hBeta : Beta.Holds beta)
    (hGne : GI.avoidsZero = true) :
    (polarCutoffBounds AI BI CI GI Beta).Encloses (polarCutoffSeries A B c g beta) 3 := by
  have hq := Bounds.mul_sound (Bounds.div_sound (Bounds.mul_sound hc hc) hg hGne)
    (Bounds.sub_sound (constantBounds_sound 1) (Bounds.mul_sound hBeta hBeta))
  have h := JetBounds.sub_sound (JetBounds.sub_sound hA
    (JetBounds.scale_sound hq (JetBounds.pow_sound (JetBounds.coordinate_sound (0 : Fin 2) 3) 2))) hB
  simpa only [polarCutoffBounds, polarCutoffSeries, Rat.cast_one, ← pow_two] using h

def polarWeightBounds (Cj G : JetBounds (Fin 2)) (R S : Bounds) : JetBounds (Fin 2) :=
  let inv := G.inverseSeries 3
  let rad := (JetBounds.constant R).add (JetBounds.coordinate (1 : Fin 2))
  (((rad.pow 2).scale S).mul Cj).mul inv

theorem polarWeightBounds_sound {Cj G : BiSeries} {CI GI : JetBounds (Fin 2)}
    {g r scale : ℝ} {R S : Bounds} (hC : CI.Encloses Cj 3) (hG : GI.Encloses G 3)
    (hg : G.constantCoeff = g) (hr : R.Holds r) (hs : S.Holds scale)
    (hGne : (GI 0).avoidsZero = true) :
    (polarWeightBounds CI GI R S).Encloses (polarWeightSeries Cj G g r scale) 3 := by
  have hG0 : (GI 0).Holds G.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using hG 0 (by simp)
  have hi := Bounds.inv_sound hG0 hGne
  have hPoly := JetBounds.finiteBinomial_sound hG hi (a := -1)
    (choose := binomialCoefficientBounds (-1)) fun j _ => by
      simpa using binomialCoefficientBounds_sound (-1) j
  have hInv := JetBounds.scale_sound hi hPoly
  rw [hg] at hInv
  have hRad := JetBounds.add_sound (JetBounds.constant_sound hr 3)
    (JetBounds.coordinate_sound (1 : Fin 2) 3)
  exact JetBounds.mul_sound
    (JetBounds.mul_sound (JetBounds.scale_sound hs (JetBounds.pow_sound hRad 2)) hC) hInv


end NymanTaylor
