/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/RadialScalingBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Radial Scaling Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.SpatialRayBounds

open Finset Finsupp MvPowerSeries

namespace NymanTaylor

def radialScalingBounds (P : JetBounds (Fin 2)) (W : Bounds) : JetBounds (Fin 2) :=
  JetBounds.substitute [0,1] P ![JetBounds.coordinate 0, (JetBounds.coordinate 1).scale W] 3

theorem radialScalingBounds_sound {P : JetBounds (Fin 2)} {p : MvPolynomial (Fin 2) ℝ}
    {w : ℝ} {W : Bounds} (hP : P.Encloses (p : BiSeries) 3) (hw : W.Holds w) :
    (radialScalingBounds P W).Encloses (radialScalePolynomial w p : BiSeries) 3 := by
  let Q : Fin 2 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0, MvPolynomial.C w * MvPolynomial.X 1]
  let J : Fin 2 → JetBounds (Fin 2) := ![JetBounds.coordinate 0,(JetBounds.coordinate 1).scale W]
  have hQ : ∀ j, (J j).Encloses (Q j : BiSeries) 3 := by
    intro j
    fin_cases j
    · simpa [Q,J,MvPolynomial.coe_X] using JetBounds.coordinate_sound (0 : Fin 2) 3
    · simpa [Q,J,MvPolynomial.coe_X, MvPolynomial.coe_C, MvPolynomial.coe_mul] using
        JetBounds.scale_sound hw (JetBounds.coordinate_sound (1 : Fin 2) 3)
  have hZero : ∀ j, (Q j : BiSeries).constantCoeff = 0 := by
    intro j
    fin_cases j <;> simp [Q, MvPolynomial.coe_X, MvPolynomial.coe_C, MvPolynomial.coe_mul]
  have h := JetBounds.substitute_sound (coordinates := [0,1]) (by decide) (by decide)
    hP hQ hZero
  have hBind : (radialScalePolynomial w p : BiSeries) =
      (p : BiSeries).subst (fun i => (Q i : BiSeries)) := by
    rw [subst_coe]
    unfold radialScalePolynomial
    rw [← MvPolynomial.aeval_eq_bind₁]
    change (MvPolynomial.coeToMvPowerSeries.algHom ℝ) (MvPolynomial.aeval Q p) = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rwa [hBind]

private theorem eval_zero_as_constantCoeff (p : MvPolynomial (Fin 2) ℝ) :
    p.eval 0 = (p : BiSeries).constantCoeff := by
  rw [← coeff_zero_eq_constantCoeff_apply, MvPolynomial.coeff_coe, MvPolynomial.eval_zero]
  simp [MvPolynomial.constantCoeff]

theorem polynomial_eval_zero_enclosed {P : JetBounds (Fin 2)} {p : MvPolynomial (Fin 2) ℝ}
    {n : ℕ} (h : P.Encloses (p : BiSeries) n) (hn : 0 < n) : (P 0).Holds (p.eval 0) := by
  rw [eval_zero_as_constantCoeff, ← coeff_zero_eq_constantCoeff_apply]
  exact h 0 (by simpa)


end NymanTaylor
