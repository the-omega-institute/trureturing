/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/JetCoefficientRecurrence
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Jet Coefficient Recurrence for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetReciprocalSquareRoot

open Finset Finsupp MvPowerSeries

namespace NymanTaylor
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def reciprocalResidualIndices (m : ι →₀ ℕ) : Finset ((ι →₀ ℕ) × (ι →₀ ℕ)) :=
  (coefficientSplits m).erase (0,m)

def squareRootResidualIndices (m : ι →₀ ℕ) : Finset ((ι →₀ ℕ) × (ι →₀ ℕ)) :=
  (reciprocalResidualIndices m).erase (m,0)

theorem reciprocalCoefficient {p : MvPowerSeries ι ℝ} (hp : p.constantCoeff ≠ 0)
    {m : ι →₀ ℕ} (hm : m ≠ 0) :
    p⁻¹.coeff m = -(∑ i ∈ reciprocalResidualIndices m, p.coeff i.1 * p⁻¹.coeff i.2) /
      p.constantCoeff := by
  let f (i : (ι →₀ ℕ) × (ι →₀ ℕ)) := p.coeff i.1 * p⁻¹.coeff i.2
  have hMem : (0,m) ∈ antidiagonal m := mem_antidiagonal.mpr (zero_add m)
  have hSum := Finset.sum_erase_add (s := antidiagonal m) (f := f) hMem
  have hProd := congrArg (fun q : MvPowerSeries ι ℝ => q.coeff m) (p.mul_inv_cancel hp)
  rw [coeff_mul, coeff_one, ite_eq_right hm] at hProd
  change (∑ i ∈ antidiagonal m, f i) = 0 at hProd
  rw [hProd, show f (0,m) = p.constantCoeff*p⁻¹.coeff m by
    simp [f, coeff_zero_eq_constantCoeff]] at hSum
  unfold reciprocalResidualIndices
  rw [coefficientSplits_eq_antidiagonal]
  apply (eq_div_iff hp).mpr
  linarith only [hSum]

theorem squareRootCoefficient {p q : MvPowerSeries ι ℝ} (hSquare : q*q = p)
    (hq : q.constantCoeff ≠ 0) {m : ι →₀ ℕ} (hm : m ≠ 0) :
    q.coeff m = (p.coeff m-∑ i ∈ squareRootResidualIndices m, q.coeff i.1 * q.coeff i.2) /
      (2*q.constantCoeff) := by
  let f (i : (ι →₀ ℕ) × (ι →₀ ℕ)) := q.coeff i.1 * q.coeff i.2
  have hOne : (0,m) ∈ antidiagonal m := mem_antidiagonal.mpr (zero_add m)
  have hTwo : (m,0) ∈ (antidiagonal m).erase (0,m) :=
    mem_erase.mpr ⟨fun e => hm (congrArg Prod.fst e), mem_antidiagonal.mpr (add_zero m)⟩
  have hSum1 := Finset.sum_erase_add (s := antidiagonal m) (f := f) hOne
  have hSum2 := Finset.sum_erase_add (s := (antidiagonal m).erase (0,m)) (f := f) hTwo
  have hProd := congrArg (fun q : MvPowerSeries ι ℝ => q.coeff m) hSquare
  rw [coeff_mul] at hProd
  change (∑ i ∈ antidiagonal m, f i) = p.coeff m at hProd
  simp only [f, coeff_zero_eq_constantCoeff] at hSum1 hSum2
  unfold squareRootResidualIndices reciprocalResidualIndices
  rw [coefficientSplits_eq_antidiagonal]
  apply (eq_div_iff (mul_ne_zero (by norm_num) hq)).mpr
  linarith only [hSum1, hSum2, hProd, mul_comm (q.coeff m) q.constantCoeff,
    show q.coeff m*(2*q.constantCoeff) = 2*(q.coeff m*q.constantCoeff) by ring]

private theorem degree_sum (a b : ι →₀ ℕ) :
    (a+b).degree = a.degree+b.degree := by
  simp [degree_eq_sum, Finset.sum_add_distrib]

theorem reciprocalResidual_degree {m : ι →₀ ℕ} {i : (ι →₀ ℕ) × (ι →₀ ℕ)}
    (hi : i ∈ reciprocalResidualIndices m) : i.2.degree < m.degree := by
  rw [reciprocalResidualIndices, coefficientSplits_eq_antidiagonal, mem_erase, mem_antidiagonal] at hi
  have hNonzero : i.1 ≠ 0 := by
    intro hz
    have h2 : i.2 = m := by simpa [hz] using hi.2
    exact hi.1 (Prod.ext hz h2)
  have hDegree : 0 < i.1.degree := by simpa [pos_iff_ne_zero, degree_eq_zero_iff] using hNonzero
  rw [← hi.2, degree_sum]
  omega

theorem squareRootResidual_degrees {m : ι →₀ ℕ} {i : (ι →₀ ℕ) × (ι →₀ ℕ)}
    (hi : i ∈ squareRootResidualIndices m) : i.1.degree < m.degree ∧ i.2.degree < m.degree := by
  rw [squareRootResidualIndices, mem_erase] at hi
  refine ⟨?_, reciprocalResidual_degree hi.2⟩
  have hmem := hi.2
  rw [reciprocalResidualIndices, coefficientSplits_eq_antidiagonal, mem_erase, mem_antidiagonal] at hmem
  have hsum : i.1+i.2 = m := hmem.2
  rw [← hsum, degree_sum]
  have hn : i.2 ≠ 0 := by
    intro hz
    exact hi.1 (Prod.ext (by simpa [hz] using hsum) hz)
  have hDegree : 0 < i.2.degree := by simpa [pos_iff_ne_zero, degree_eq_zero_iff] using hn
  omega


end NymanTaylor
