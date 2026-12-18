/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/NodeJetBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Node Jet Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.FaceLevelBounds
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.AlgebraicPolarNodes

open Finset Finsupp MvPowerSeries Real

namespace NymanTaylor

def JetBounds.bivariateCoeff (I : JetBounds (Fin 2)) (i j : ℕ) : Bounds :=
  I (ofCoordinates ![i,j])

theorem JetBounds.bivariateCoeff_sound {I : JetBounds (Fin 2)} {p : BiSeries} {n i j : ℕ}
    (hI : I.Encloses p n) (hij : i+j < n) :
    (I.bivariateCoeff i j).Holds (p.coeff (exponent i j)) := by
  have he : ofCoordinates ![i,j] = exponent i j := by
    ext q
    fin_cases q <;> simp [exponent_apply_zero, exponent_apply_one]
  exact he ▸ hI _ (by rw [he, degree_exponent]; exact hij)

def nodeQuadraticBounds (F A : JetBounds (Fin 2)) (R : Bounds) : Bounds :=
  let f := F.bivariateCoeff
  let a := A.bivariateCoeff
  let denominator := (constantBounds 2).mul R
  let b₁ := ((constantBounds 0).sub (f 1 0)).div denominator
  let diff := ((f 2 0).add ((f 1 1).mul b₁)).add (b₁.mul b₁)
  let b₂ := ((constantBounds 0).sub diff).div denominator
  (((a 2 0).add ((a 1 1).mul b₁)).add ((a 0 2).mul (b₁.mul b₁))).add ((a 0 1).mul b₂)

end NymanTaylor
