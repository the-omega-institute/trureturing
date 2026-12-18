/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/Certificate/JetBoundsExpression
   generality: I
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Jet Bounds Expression for the cancelling-ray coefficient proof. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.SecondVariation.Certificate.JetBoundsBinomial

open Finset Finsupp MvPowerSeries

namespace NymanTaylor

theorem normalizedBinomial_constantCoeff {ι : Type*} [Finite ι]
    (a : ℝ) (p : MvPowerSeries ι ℝ) :
    (normalizedBinomial p.constantCoeff a p).constantCoeff = 1 := by
  have h := congrArg (fun f : MvPolynomial ι ℝ => f.constantCoeff)
    (normalized_binomial_truncation 1 a p.constantCoeff p rfl)
  simpa [constantCoeff_truncTotal_eq_ite] using h

theorem expression_series_constantCoeff {ι : Type*} [Fintype ι] (e : TaylorExpression ι) :
    e.series.constantCoeff = e.eval 0 := by
  induction e with
  | const c => simp [TaylorExpression.series, TaylorExpression.eval]
  | coord i => simp [TaylorExpression.series, TaylorExpression.eval]
  | add a b ha hb => simp [TaylorExpression.series, TaylorExpression.eval, ha, hb]
  | sub a b ha hb => simp [TaylorExpression.series, TaylorExpression.eval, ha, hb]
  | mul a b ha hb => simp [TaylorExpression.series, TaylorExpression.eval, ha, hb]
  | inv a ha =>
    simp [TaylorExpression.series, TaylorExpression.eval, ← ha, normalizedBinomial_constantCoeff]
  | sqrt a ha =>
    simp [TaylorExpression.series, TaylorExpression.eval, ← ha, normalizedBinomial_constantCoeff]

def binomialCoefficientBounds (a : ℚ) (j : ℕ) : Bounds :=
  constantBounds ((∏ i ∈ range j, (a - i)) / j.factorial)

private theorem desc_factorial_eval (a : ℝ) (j : ℕ) :
    (descPochhammer ℤ j).smeval a = ∏ i ∈ range j, (a - i) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, prod_range_succ]
    have hj : (j : Polynomial ℤ).smeval a = (j : ℝ) := by
      rw [← Polynomial.C_eq_natCast, Polynomial.smeval_C]
      simp
    simp [hj]

theorem binomialCoefficientBounds_sound (a : ℚ) (j : ℕ) :
    (binomialCoefficientBounds a j).Holds (Ring.choose (a : ℝ) j) := by
  rw [Ring.choose_eq_smul, desc_factorial_eval, smul_eq_mul, mul_comm, ← div_eq_mul_inv]
  unfold binomialCoefficientBounds
  convert constantBounds_sound ((∏ i ∈ range j, (a - i)) / j.factorial) using 1
  push_cast
  rfl

def JetBounds.inverseSeries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : JetBounds ι) (n : ℕ) : JetBounds ι :=
  (p.finiteBinomial (p 0).inv (binomialCoefficientBounds (-1)) n).scale (p 0).inv

def JetBounds.squareRootSeries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : JetBounds ι) (root : Bounds) (n : ℕ) : JetBounds ι :=
  (p.finiteBinomial (p 0).inv (binomialCoefficientBounds (1/2)) n).scale root

theorem JetBounds.inverseSeries_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : JetBounds ι} {e : TaylorExpression ι} {n : ℕ}
    (hp : p.Encloses e.series n) (hn : 0 < n) (hi : (p 0).avoidsZero = true) :
    (p.inverseSeries n).Encloses (TaylorExpression.inv e).series n := by
  have hc : (p 0).Holds e.series.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using hp 0 (by simpa using hn)
  have hInv := Bounds.inv_sound hc hi
  have h := JetBounds.finiteBinomial_sound hp hInv
    (choose := binomialCoefficientBounds (-1))
    (a := -1) fun j _ => by simpa using binomialCoefficientBounds_sound (-1) j
  simpa [JetBounds.inverseSeries, TaylorExpression.series, expression_series_constantCoeff] using
    JetBounds.scale_sound hInv h

theorem JetBounds.squareRootSeries_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {p : JetBounds ι} {root : Bounds} {e : TaylorExpression ι} {n : ℕ}
    (hp : p.Encloses e.series n) (hn : 0 < n) (hi : (p 0).avoidsZero = true)
    (hr : (p 0).sqrtCheck root = true) :
    (p.squareRootSeries root n).Encloses (TaylorExpression.sqrt e).series n := by
  have hc : (p 0).Holds e.series.constantCoeff := by
    simpa [coeff_zero_eq_constantCoeff] using hp 0 (by simpa using hn)
  have hInv := Bounds.inv_sound hc hi
  have h := JetBounds.finiteBinomial_sound hp hInv
    (choose := binomialCoefficientBounds (1/2))
    (a := 1/2) fun j _ => by simpa using binomialCoefficientBounds_sound (1/2) j
  simpa [JetBounds.squareRootSeries, TaylorExpression.series, expression_series_constantCoeff] using
    JetBounds.scale_sound (Bounds.sqrt_sound hc hr) h


end NymanTaylor
