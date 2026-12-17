/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/RayDepthScalarBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Ray Depth Scalar Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.RayDepthCoefficients

open Finsupp MvPowerSeries Real
namespace NymanTaylor

def depthPowerCoefficientBounds (I : JetBounds (Fin 2)) (L : Bounds) (i j : ℕ) : Bounds :=
  (I.bivariateCoeff i j).mul (((JetBounds.constant (ι := Fin 2) L).pow j) 0)

theorem depthPowerCoefficientBounds_sound {I : Fin 2 → JetBounds (Fin 2)}
    {L : Bounds} {rho k slope : ℝ}
    (hI : DepthEnclosure I rho k) (hL : L.Holds slope)
    (q : Fin 2) {i j : ℕ} (h : i+j < 4) :
    (depthPowerCoefficientBounds (I q) L i j).Holds (rayDepthCoeff rho k slope q i j) := by
  have hPow := JetBounds.pow_sound (JetBounds.constant_sound (ι := Fin 2) hL 1) j 0 (by simp)
  have hValue : ((JetBounds.constant (ι := Fin 2) L).pow j 0).Holds (slope^j) := by
    simpa [coeff_zero_eq_constantCoeff] using hPow
  exact Bounds.mul_sound (JetBounds.bivariateCoeff_sound (hI q) h) hValue

def rayDepthLinearBounds (I : JetBounds (Fin 2)) (L : Bounds) : Bounds :=
  (depthPowerCoefficientBounds I L 1 0).add (depthPowerCoefficientBounds I L 0 1)

def rayDepthQuadraticBounds (I : JetBounds (Fin 2)) (L : Bounds) : Bounds :=
  ((depthPowerCoefficientBounds I L 2 0).add (depthPowerCoefficientBounds I L 1 1)).add
    (depthPowerCoefficientBounds I L 0 2)

def rayDepthCubicBounds (I : JetBounds (Fin 2)) (L : Bounds) : Bounds :=
  (((depthPowerCoefficientBounds I L 3 0).add (depthPowerCoefficientBounds I L 2 1)).add
    (depthPowerCoefficientBounds I L 1 2)).add (depthPowerCoefficientBounds I L 0 3)

theorem rayDepthScalarBounds_sound {I : Fin 2 → JetBounds (Fin 2)} {L : Bounds}
    {rho k slope : ℝ} (hI : DepthEnclosure I rho k) (hL : L.Holds slope) (q : Fin 2) :
    let c := rayDepthCoeff rho k slope q
    (rayDepthLinearBounds (I q) L).Holds (c 1 0+c 0 1) ∧
    (rayDepthQuadraticBounds (I q) L).Holds (c 2 0+c 1 1+c 0 2) ∧
    (rayDepthCubicBounds (I q) L).Holds (c 3 0+c 2 1+c 1 2+c 0 3) := by
  let h (i j : ℕ) (hij : i+j < 4) := depthPowerCoefficientBounds_sound hI hL q hij
  exact ⟨Bounds.add_sound (h 1 0 (by decide)) (h 0 1 (by decide)),
    Bounds.add_sound (Bounds.add_sound (h 2 0 (by decide)) (h 1 1 (by decide))) (h 0 2 (by decide)),
    Bounds.add_sound (Bounds.add_sound (Bounds.add_sound (h 3 0 (by decide)) (h 2 1 (by decide)))
      (h 1 2 (by decide))) (h 0 3 (by decide))⟩

end NymanTaylor
