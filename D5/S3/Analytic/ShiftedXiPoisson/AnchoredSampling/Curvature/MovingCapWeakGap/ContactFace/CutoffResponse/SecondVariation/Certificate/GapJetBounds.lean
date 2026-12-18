/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/GapJetBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Gap Jet Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.RayJetBounds

open Finset Finsupp MvPowerSeries
open NymanTaylor (timeVariable directionVariable)

namespace NymanTaylor

abbrev DepthEnclosure (I : Fin 2 → JetBounds (Fin 2)) (rho k : ℝ) : Prop :=
  ∀ i, (I i).Encloses (stationarySeries (stationaryGradientSeries rho k)
    (stationaryCurvature rho) 3 i) 4

def gapJetCoeff (I : Fin 2 → JetBounds (Fin 2)) (a b : ℕ) : Bounds :=
  ((I 1).sub (I 0)) (ofCoordinates ![a,b])

theorem gapJetCoeff_sound {I : Fin 2 → JetBounds (Fin 2)} {rho k : ℝ}
    (hI : DepthEnclosure I rho k) {a b : ℕ} (hab : a+b < 4) :
    (gapJetCoeff I a b).Holds (gapCoefficientAt rho k a b) :=
  by
    have he : ofCoordinates ![a,b] = exponent a b := by
      ext i
      fin_cases i
      · simp [exponent_apply_zero]
      · simp [exponent_apply_one]
    unfold gapJetCoeff
    rw [he]
    exact JetBounds.sub_sound (hI 1) (hI 0) (exponent a b) (by rwa [degree_exponent])

private def timeJet : JetBounds (Fin 2) := JetBounds.coordinate 0
private def radiusJet : JetBounds (Fin 2) := JetBounds.coordinate 1

def rayOffsetBounds (I : Fin 2 → JetBounds (Fin 2)) (S L : Bounds) :
    JetBounds (Fin 2) :=
  (timeJet.scale (L.sub S)).add
    ((timeJet.pow 2).scale ((gapJetCoeff I 2 0).add (S.mul (gapJetCoeff I 1 1))))

def rayRatioBounds (I : Fin 2 → JetBounds (Fin 2)) (S L : Bounds) : JetBounds (Fin 2) :=
  (timeJet.scale (gapJetCoeff I 1 1)).add
    ((timeJet.pow 2).scale ((gapJetCoeff I 2 1).add ((L.add S).mul (gapJetCoeff I 1 2))))

theorem rayOffsetBounds_sound {I : Fin 2 → JetBounds (Fin 2)} {rho k s slope : ℝ}
    {S L : Bounds} (hI : DepthEnclosure I rho k) (hs : S.Holds s) (hL : L.Holds slope) :
    (rayOffsetBounds I S L).Encloses (rayOffset rho k s slope : MvPowerSeries (Fin 2) ℝ) 3 := by
  have hTime := JetBounds.coordinate_sound (0 : Fin 2) 3
  have h₁ := JetBounds.scale_sound (Bounds.sub_sound hL hs) hTime
  have h₂ := JetBounds.scale_sound
    (Bounds.add_sound (gapJetCoeff_sound hI (a := 2) (b := 0) (by decide))
      (Bounds.mul_sound hs (gapJetCoeff_sound hI (a := 1) (b := 1) (by decide))))
    (JetBounds.pow_sound hTime 2)
  simp only [rayOffsetBounds, rayOffset, timeVariable, MvPolynomial.coe_X, MvPolynomial.coe_add, MvPolynomial.coe_mul,
    MvPolynomial.coe_pow, MvPolynomial.coe_C]
  exact JetBounds.add_sound h₁ h₂

theorem rayRatioBounds_sound {I : Fin 2 → JetBounds (Fin 2)} {rho k s slope : ℝ}
    {S L : Bounds} (hI : DepthEnclosure I rho k) (hs : S.Holds s) (hL : L.Holds slope) :
    (rayRatioBounds I S L).Encloses (rayRatioCorrection rho k s slope : MvPowerSeries (Fin 2) ℝ) 3 := by
  have hTime := JetBounds.coordinate_sound (0 : Fin 2) 3
  have h₁ := JetBounds.scale_sound (gapJetCoeff_sound hI (a := 1) (b := 1) (by decide)) hTime
  have h₂ := JetBounds.scale_sound
    (Bounds.add_sound (gapJetCoeff_sound hI (a := 2) (b := 1) (by decide))
      (Bounds.mul_sound (Bounds.add_sound hL hs) (gapJetCoeff_sound hI (a := 1) (b := 2) (by decide))))
    (JetBounds.pow_sound hTime 2)
  simp only [rayRatioBounds, rayRatioCorrection, timeVariable, MvPolynomial.coe_X, MvPolynomial.coe_add, MvPolynomial.coe_mul,
    MvPolynomial.coe_pow, MvPolynomial.coe_C]
  exact JetBounds.add_sound h₁ h₂

def rayChartBounds (I : Fin 2 → JetBounds (Fin 2)) (S L : Bounds)
    (v z : Bounds × Bounds) : Fin 7 → JetBounds (Fin 2) :=
  let ratio := rayRatioBounds I S L
  ![timeJet, timeJet.scale L, rayDepthBounds (I 0) L, rayDepthBounds (I 1) L,
    (radiusJet.scale v.1).add (ratio.scale z.1), (radiusJet.scale v.2).add (ratio.scale z.2),
    rayOffsetBounds I S L]

theorem rayChartBounds_sound {I : Fin 2 → JetBounds (Fin 2)} {rho k s slope : ℝ} {S L : Bounds}
    {v z : ℝ × ℝ} {V Z : Bounds × Bounds}
    (hI : DepthEnclosure I rho k) (hs : S.Holds s) (hL : L.Holds slope)
    (hv : V.1.Holds v.1 ∧ V.2.Holds v.2) (hz : Z.1.Holds z.1 ∧ Z.2.Holds z.2)
    (i : Fin 7) :
    (rayChartBounds I S L V Z i).Encloses
      (rayChartPolynomial rho k s slope v z i : MvPowerSeries (Fin 2) ℝ) 3 := by
  have hRadius := JetBounds.coordinate_sound (1 : Fin 2) 3
  have hRatio := rayRatioBounds_sound hI hs hL
  fin_cases i <;> simp [rayChartBounds, rayChartPolynomial, timeVariable, directionVariable,
    MvPolynomial.coe_X, MvPolynomial.coe_C, MvPolynomial.coe_mul, MvPolynomial.coe_add]
  · exact JetBounds.coordinate_sound 0 3
  · exact JetBounds.scale_sound hL (JetBounds.coordinate_sound 0 3)
  · exact rayDepthBounds_sound hL (hI 0)
  · exact rayDepthBounds_sound hL (hI 1)
  · exact JetBounds.add_sound (JetBounds.scale_sound hv.1 hRadius) (JetBounds.scale_sound hz.1 hRatio)
  · exact JetBounds.add_sound (JetBounds.scale_sound hv.2 hRadius) (JetBounds.scale_sound hz.2 hRatio)
  · exact rayOffsetBounds_sound hI hs hL

end NymanTaylor
