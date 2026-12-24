/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/SpatialAverageTruncation
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Spatial Average Truncation for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.ReducedSpatialAverage

open Finset Finsupp MvPowerSeries
open NymanTaylor (weightCoefficients coeff_weightCoefficients cast_moment spatialAverage_eq_bind_weighted)

namespace NymanTaylor

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Finite κ]

theorem truncTotal_spatialAverage_truncTotal
    (j : ι) (a b : ℚ) (P : MvPolynomial ι ℝ) (Q : ι → MvPolynomial κ ℝ)
    (hZero : ∀ i, ((Q i : MvPowerSeries κ ℝ)).constantCoeff = 0) (n : ℕ) :
    let A := spatialAveragePolynomial j a b P Q
    let B := spatialAveragePolynomial j a b ((P : MvPowerSeries ι ℝ).truncTotal n) Q
    (A : MvPowerSeries κ ℝ).truncTotal n = (B : MvPowerSeries κ ℝ).truncTotal n := by
  classical
  intro A B
  let l := max n (P.totalDegree+1)
  have hL : (P : MvPowerSeries ι ℝ).truncTotal l = P := by
    apply (truncTotal_coe_eq_self_iff P (by dsimp [l]; omega)).mpr
    dsimp [l]
    omega
  let W := weightCoefficients j a b (P : MvPowerSeries ι ℝ)
  let q (i : ι) := (Q i : MvPowerSeries κ ℝ)
  have hBind (p : MvPolynomial ι ℝ) :
      ((MvPolynomial.bind₁ Q p : MvPolynomial κ ℝ) : MvPowerSeries κ ℝ) =
        (p : MvPowerSeries ι ℝ).subst q := by
    rw [subst_coe, ← MvPolynomial.aeval_eq_bind₁]
    change (MvPolynomial.coeToMvPowerSeries.algHom ℝ) (MvPolynomial.aeval Q p) = _
    rw [MvPolynomial.comp_aeval_apply]
    rfl
  have hA : (A : MvPowerSeries κ ℝ) = (W.truncTotal l : MvPowerSeries ι ℝ).subst q := by
    unfold A
    rw [← hL, spatialAverage_eq_bind_weighted, hBind]
  have hB : (B : MvPowerSeries κ ℝ) = (W.truncTotal n : MvPowerSeries ι ℝ).subst q := by
    unfold B
    rw [spatialAverage_eq_bind_weighted, hBind]
  rw [hA,hB,truncTotal_subst_eq_truncTotal_truncTotal_subst (k := n) hZero]
  congr 2
  ext m
  rw [MvPolynomial.coeff_coe, MvPolynomial.coeff_coe,
    coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
  split_ifs with hm <;> try rfl
  rw [MvPolynomial.coeff_coe, coeff_truncTotal W (hm.trans_le (le_max_left ..))]



end NymanTaylor
