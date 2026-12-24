/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/RayJetBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Ray Jet Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.SpatialJetBounds
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.RayChart

open Finset Finsupp MvPowerSeries
namespace NymanTaylor

theorem JetBounds.substitutePolynomial_sound
    {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {coordinates : List ι} (hDistinct : coordinates.Nodup) (hComplete : coordinates.toFinset = univ)
    {I : JetBounds ι} {J : ι → JetBounds κ} {p : MvPowerSeries ι ℝ}
    {Q : ι → MvPolynomial κ ℝ} {n : ℕ}
    (hI : I.Encloses p n) (hJ : ∀ i, (J i).Encloses (Q i : MvPowerSeries κ ℝ) n)
    (hZero : ∀ i, ((Q i : MvPowerSeries κ ℝ)).constantCoeff = 0)
    {l : ℕ} (hln : n ≤ l) :
    (JetBounds.substitute coordinates I J n).Encloses
      ((MvPolynomial.bind₁ Q (p.truncTotal l) : MvPolynomial κ ℝ) : MvPowerSeries κ ℝ) n := by
  have hP : I.Encloses (p.truncTotal l : MvPowerSeries ι ℝ) n := by
    intro m hm
    rw [MvPolynomial.coeff_coe, coeff_truncTotal p (hm.trans_le hln)]
    exact hI m hm
  have hh := JetBounds.substitute_sound hDistinct hComplete hP hJ hZero
  have hBind : ((MvPolynomial.bind₁ Q (p.truncTotal l) : MvPolynomial κ ℝ) : MvPowerSeries κ ℝ) =
      (p.truncTotal l : MvPowerSeries ι ℝ).subst (fun i => (Q i : MvPowerSeries κ ℝ)) := by
    rw [subst_coe, ← MvPolynomial.aeval_eq_bind₁]
    change (MvPolynomial.coeToMvPowerSeries.algHom ℝ)
        (MvPolynomial.aeval Q (p.truncTotal l)) = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rwa [← hBind] at hh

def rayDepthBounds (I : JetBounds (Fin 2)) (slope : Bounds) : JetBounds (Fin 2) :=
  JetBounds.substitute [0,1] I ![JetBounds.coordinate 0, (JetBounds.coordinate 0).scale slope] 3

theorem rayDepthBounds_sound {rho k slope : ℝ} {S : Bounds} {I : JetBounds (Fin 2)} {i : Fin 2}
    (hs : S.Holds slope)
    (hI : I.Encloses (stationarySeries (stationaryGradientSeries rho k) (stationaryCurvature rho) 3 i) 4) :
    (rayDepthBounds I S).Encloses (rayDepth rho k slope i : MvPowerSeries (Fin 2) ℝ) 3 := by
  let Q : Fin 2 → MvPolynomial (Fin 2) ℝ := ![MvPolynomial.X 0, MvPolynomial.C slope * MvPolynomial.X 0]
  let J : Fin 2 → JetBounds (Fin 2) := ![JetBounds.coordinate 0, (JetBounds.coordinate 0).scale S]
  have hQ : ∀ j, (J j).Encloses (Q j : MvPowerSeries (Fin 2) ℝ) 3 := by
    intro j
    fin_cases j
    · simpa [Q,J,MvPolynomial.coe_X] using JetBounds.coordinate_sound (0 : Fin 2) 3
    · simpa [Q,J,MvPolynomial.coe_X, MvPolynomial.coe_C, MvPolynomial.coe_mul] using
        JetBounds.scale_sound hs (JetBounds.coordinate_sound (0 : Fin 2) 3)
  have hZero : ∀ j, ((Q j : MvPowerSeries (Fin 2) ℝ)).constantCoeff = 0 := by
    intro j
    fin_cases j <;> simp [Q, MvPolynomial.coe_X, MvPolynomial.coe_C, MvPolynomial.coe_mul]
  exact JetBounds.substitutePolynomial_sound (coordinates := [0,1]) (l := 4)
    (by decide) (by decide) (fun m hm => hI m (by omega)) hQ hZero (by decide)

end NymanTaylor
