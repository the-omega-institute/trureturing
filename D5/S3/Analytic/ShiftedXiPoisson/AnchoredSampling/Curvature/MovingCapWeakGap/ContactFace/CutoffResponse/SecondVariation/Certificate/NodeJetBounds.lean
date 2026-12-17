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

theorem nodeQuadraticBounds_sound {F A : JetBounds (Fin 2)} {R : Bounds}
    {rho k s slope θ β w : ℝ}
    (hF : F.Encloses (nodeCutoffSeries rho k s slope θ β √(contactLevel rho)) 3)
    (hA : A.Encloses (nodeWeightSeries rho k s slope θ w √(contactLevel rho)) 3)
    (hR : R.Holds √(contactLevel rho)) (hR₀ : ((constantBounds 2).mul R).avoidsZero = true) :
    (nodeQuadraticBounds F A R).Holds (nodeQuadraticCoefficient rho k s slope θ β w) := by
  have hDen := Bounds.mul_sound (constantBounds_sound 2) hR
  have hf (i j : ℕ) (h : i+j < 3) :=
    F.bivariateCoeff_sound hF h
  have ha (i j : ℕ) (h : i+j < 3) :=
    A.bivariateCoeff_sound hA h
  have hb₁ := Bounds.div_sound
    (Bounds.sub_sound (constantBounds_sound 0) (hf 1 0 (by decide))) hDen hR₀
  have hb₂ := Bounds.div_sound
    (Bounds.sub_sound (constantBounds_sound 0)
      (Bounds.add_sound (Bounds.add_sound (hf 2 0 (by decide))
        (Bounds.mul_sound (hf 1 1 (by decide)) hb₁)) (Bounds.mul_sound hb₁ hb₁))) hDen hR₀
  have result := Bounds.add_sound
    (Bounds.add_sound (Bounds.add_sound (ha 2 0 (by decide))
      (Bounds.mul_sound (ha 1 1 (by decide)) hb₁))
      (Bounds.mul_sound (ha 0 2 (by decide)) (Bounds.mul_sound hb₁ hb₁)))
    (Bounds.mul_sound (ha 0 1 (by decide)) hb₂)
  have hDegree {i j : ℕ} (h : i+j < 3) : (exponent i j).degree < 3 := by rwa [degree_exponent]
  simpa only [nodeQuadraticBounds, nodeQuadraticCoefficient, pow_two, Rat.cast_ofNat, Rat.cast_zero,
    zero_sub, coeff_truncTotal _ (hDegree (by decide : 1+0 < 3)),
    coeff_truncTotal _ (hDegree (by decide : 2+0 < 3)),
    coeff_truncTotal _ (hDegree (by decide : 1+1 < 3)),
    coeff_truncTotal _ (hDegree (by decide : 0+2 < 3)),
    coeff_truncTotal _ (hDegree (by decide : 0+1 < 3))] using result


end NymanTaylor
