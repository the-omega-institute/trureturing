/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SpatialJetBounds
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Spatial Jet Bounds for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetSubstitution
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Taylor.SpatialAverage

open Finset Finsupp MvPowerSeries

namespace NymanTaylor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def moment (a b : ℚ) (r : ℕ) : ℚ := a/(r+1)+b/(r+2)

theorem cast_moment (a b : ℚ) (r : ℕ) :
    (moment a b r : ℝ) = (a:ℝ)/(r+1)+(b:ℝ)/(r+2) := by simp [moment]

noncomputable def weightCoefficients (j : ι) (a b : ℚ) (p : MvPowerSeries ι ℝ) :
    MvPowerSeries ι ℝ :=
  fun m => (moment a b (m j) : ℝ) * p.coeff m

omit [Fintype ι] [DecidableEq ι] in
theorem coeff_weightCoefficients (j : ι) (a b : ℚ) (p : MvPowerSeries ι ℝ) (m : ι →₀ ℕ) :
    (weightCoefficients j a b p).coeff m = (moment a b (m j) : ℝ) * p.coeff m := rfl

def JetBounds.spatialAverage (coordinates : List ι) (j : ι) (a b : ℚ)
    (I : JetBounds ι) (Q : ι → JetBounds κ) (n : ℕ) : JetBounds κ :=
  JetBounds.substitute coordinates (fun m => (constantBounds (moment a b (m j))).mul (I m)) Q n

omit [Fintype κ] [DecidableEq κ] in
theorem spatialAverage_eq_bind_weighted (j : ι) (a b : ℚ)
    (p : MvPowerSeries ι ℝ) (Q : ι → MvPolynomial κ ℝ) (n : ℕ) :
    spatialAveragePolynomial j a b (p.truncTotal n) Q =
      MvPolynomial.bind₁ Q ((weightCoefficients j a b p).truncTotal n) := by
  let P := p.truncTotal n
  let W := exponentWindow (ι := ι) n
  have hSupport : P.support ⊆ W := by
    intro m hm
    apply mem_exponentWindow.mpr
    contrapose! hm
    exact MvPolynomial.notMem_support_iff.mpr (coeff_truncTotal_eq_zero p hm)
  have hTrunc : (weightCoefficients j a b p).truncTotal n =
      ∑ m ∈ W, MvPolynomial.monomial m ((weightCoefficients j a b p).coeff m) := by
    have hWin : (finite_of_degree_lt n).toFinset = W := by
      ext m
      simp [W, mem_exponentWindow]
    simp [truncTotal, hWin, truncFinset]
  rw [spatialAveragePolynomial, hTrunc, map_sum]
  symm
  calc
    _ = ∑ m ∈ W, MvPolynomial.C
        (((a:ℝ)/((m j : ℝ)+1)+(b:ℝ)/((m j : ℝ)+2))*P.coeff m) *
        ∏ i, Q i ^ m i := by
      apply sum_congr rfl
      intro m hm
      rw [MvPolynomial.bind₁_monomial, coeff_weightCoefficients, cast_moment]
      have hProd : ∏ i ∈ m.support, Q i ^ m i = ∏ i, Q i ^ m i := by
        apply Finset.prod_subset (subset_univ _)
        intro i _ hi
        rw [notMem_support_iff.mp hi, pow_zero]
      rw [hProd]
      have hc : P.coeff m = p.coeff m := coeff_truncTotal p (mem_exponentWindow.mp hm)
      rw [hc]
    _ = _ := by
      symm
      refine Finset.sum_subset hSupport ?_
      intro m _ hm
      have hz : ((p.truncTotal n).coeff m) = 0 := MvPolynomial.notMem_support_iff.mp hm
      simp only [hz, mul_zero, map_zero, zero_mul]

theorem JetBounds.spatialAverage_sound {coordinates : List ι} (hDistinct : coordinates.Nodup)
    (hComplete : coordinates.toFinset = univ)
    {I : JetBounds ι} {J : ι → JetBounds κ} {p : MvPowerSeries ι ℝ}
    {Q : ι → MvPolynomial κ ℝ} {n : ℕ}
    (hI : I.Encloses p n) (hJ : ∀ i, (J i).Encloses (Q i : MvPowerSeries κ ℝ) n)
    (hZero : ∀ i, ((Q i : MvPowerSeries κ ℝ)).constantCoeff = 0)
    (j : ι) (a b : ℚ) :
    (I.spatialAverage coordinates j a b J n).Encloses
      (spatialAveragePolynomial j (a:ℝ) (b:ℝ) (p.truncTotal n) Q : MvPowerSeries κ ℝ) n := by
  have hWeighted : JetBounds.Encloses
    (fun m => (constantBounds (moment a b (m j))).mul (I m))
    (weightCoefficients j a b p) n := by
    intro m hm
    exact Bounds.mul_sound (constantBounds_sound _) (hI m hm)
  have hSubst := JetBounds.substitute_sound hDistinct hComplete hWeighted hJ hZero
  intro m hm
  have hTrunc := truncTotal_subst_eq_truncTotal_truncTotal_subst
    (k := n) (f := weightCoefficients j a b p) hZero
  have hCoeff := congrArg (fun q : MvPolynomial κ ℝ => q.coeff m) hTrunc
  simp only [coeff_truncTotal _ hm] at hCoeff
  rw [spatialAverage_eq_bind_weighted]
  have hBind : ((MvPolynomial.bind₁ Q ((weightCoefficients j a b p).truncTotal n) :
      MvPolynomial κ ℝ) : MvPowerSeries κ ℝ) =
      ((weightCoefficients j a b p).truncTotal n : MvPowerSeries ι ℝ).subst
        (fun i => (Q i : MvPowerSeries κ ℝ)) := by
    rw [subst_coe, ← MvPolynomial.aeval_eq_bind₁]
    change (MvPolynomial.coeToMvPowerSeries.algHom ℝ)
        (MvPolynomial.aeval Q ((weightCoefficients j a b p).truncTotal n)) = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  rw [hBind, ← hCoeff]
  exact hSubst m hm


end NymanTaylor
