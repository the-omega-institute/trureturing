/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/DirectionalNodeBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Directional Node Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.RadialScalingBounds

open Finset Finsupp MvPowerSeries Real
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapWeakGap

namespace NymanTaylor
noncomputable section

private theorem constantCoeff_polynomial_eq_eval_zero (P : MvPolynomial (Fin 2) ℝ) :
    (P : BiSeries).constantCoeff = P.eval 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, MvPolynomial.eval_zero]
  simp [MvPolynomial.constantCoeff]

theorem nodeQuadraticBounds_sound_for_series {F A : JetBounds (Fin 2)} {R : Bounds}
    {f a : BiSeries} {r : ℝ}
    (hF : F.Encloses f 3) (hA : A.Encloses a 3)
    (hR : R.Holds r) (hR₀ : ((constantBounds 2).mul R).avoidsZero = true) :
    let f (i j : ℕ) := (f.truncTotal 3).coeff (exponent i j)
    let a (i j : ℕ) := (a.truncTotal 3).coeff (exponent i j)
    let b₁ := -f 1 0/(2*r)
    let b₂ := -(f 2 0+f 1 1*b₁+b₁^2)/(2*r)
    (nodeQuadraticBounds F A R).Holds (a 2 0+a 1 1*b₁+a 0 2*b₁^2+a 0 1*b₂) := by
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
  simpa only [nodeQuadraticBounds, pow_two, Rat.cast_ofNat, Rat.cast_zero,
    zero_sub, coeff_truncTotal _ (hDegree (by decide : 1+0 < 3)),
    coeff_truncTotal _ (hDegree (by decide : 2+0 < 3)),
    coeff_truncTotal _ (hDegree (by decide : 1+1 < 3)),
    coeff_truncTotal _ (hDegree (by decide : 0+2 < 3)),
    coeff_truncTotal _ (hDegree (by decide : 0+1 < 3))] using result

def directionalNodeBounds (E C₀ G₀ C₁ G₁ face : JetBounds (Fin 2))
    (R Beta W Scale : Bounds) : Bounds :=
  let cutoff := polarCutoffBounds E face (C₀ 0) (G₀ 0) Beta
  let weight := polarWeightBounds (radialScalingBounds C₁ W) (radialScalingBounds G₁ W) R Scale
  nodeQuadraticBounds cutoff weight R

theorem directionalNodeBounds_sound {rho k s slope β w scale : ℝ} {v : ℝ × ℝ}
    {R Beta W Scale : Bounds} {E C₀ G₀ C₁ G₁ face : JetBounds (Fin 2)}
    (hR : R.Holds √(contactLevel rho)) (hB : Beta.Holds β) (hW : W.Holds w)
    (hScale : Scale.Holds scale)
    (hScaleEq : scale = 4*w/(√(5*anchorScaleCoefficient rho 1)*
      √(radialCoefficient rho rho 1)))
    (hFace : face.Encloses (faceLevelSeries rho k s slope) 3)
    (hR0 : ((constantBounds 2).mul R).avoidsZero = true)
    (hG0 : (G₀ 0).avoidsZero = true)
    (hG1 : (radialScalingBounds G₁ W 0).avoidsZero = true) :
    let r := √(contactLevel rho)
    E.Encloses (rayEnergyPolynomial rho k s slope (r • v) v 0 : BiSeries) 3 →
    C₀.Encloses (rayMixedPolynomial rho k s slope (r • v) v 0 : BiSeries) 3 →
    G₀.Encloses (raySeparationPolynomial rho k s slope (r • v) v 0 : BiSeries) 3 →
    C₁.Encloses (rayMixedPolynomial rho k s slope ((r*w) • v) v 0 : BiSeries) 3 →
    G₁.Encloses (raySeparationPolynomial rho k s slope ((r*w) • v) v 0 : BiSeries) 3 →
    (directionalNodeBounds E C₀ G₀ C₁ G₁ face R Beta W Scale).Holds
      (nodeCoefficientInDirection rho k s slope v β w) := by
  intro r hE hC₀ hG₀ hC₁ hG₁
  have hCut := polarCutoffBounds_sound hE hFace (polynomial_eval_zero_enclosed hC₀ (by decide))
    (polynomial_eval_zero_enclosed hG₀ (by decide)) hB hG0
  have hScaledC := radialScalingBounds_sound hC₁ hW
  have hScaledG := radialScalingBounds_sound hG₁ hW
  have hWeight := polarWeightBounds_sound hScaledC hScaledG
    (constantCoeff_polynomial_eq_eval_zero _) hR hScale hG1
  rw [hScaleEq] at hWeight
  let F := polarCutoffBounds E face (C₀ 0) (G₀ 0) Beta
  let A := polarWeightBounds (radialScalingBounds C₁ W) (radialScalingBounds G₁ W) R Scale
  let fp := (polarCutoffSeries (rayEnergyPolynomial rho k s slope (r • v) v 0)
    (faceLevelSeries rho k s slope)
    ((rayMixedPolynomial rho k s slope (r • v) v 0).eval 0)
    ((raySeparationPolynomial rho k s slope (r • v) v 0).eval 0) β)
  let Cj := radialScalePolynomial w (rayMixedPolynomial rho k s slope ((r*w) • v) v 0)
  let G := radialScalePolynomial w (raySeparationPolynomial rho k s slope ((r*w) • v) v 0)
  let ap := polarWeightSeries Cj G (G.eval 0) r
    (4*w/(√(5*anchorScaleCoefficient rho 1)*
      √(radialCoefficient rho rho 1)))
  exact nodeQuadraticBounds_sound_for_series (F := F) (A := A) (f := fp) (a := ap)
    hCut hWeight hR hR0


end
end NymanTaylor
