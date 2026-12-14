/- GID: D5/S3/Analytic/ChammamHermiteIndex/MixturePositivity
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Beta averaging and strict positivity of the Hermite Cauchy square. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Analytic.ChammamHermiteIndex.MomentOperators
import D5.S3.Analytic.ChammamCauchyPositivity
import D5.S3.Analytic.KummerRatio.BetaIntegral
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Basis
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Data.Nat.Choose.Central
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.RingTheory.Polynomial.Hermite.Basic
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.RingTheory.PowerSeries.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

namespace D5.S3.Analytic.ChammamHermiteIndex

/-! ## Normalized beta moments -/

namespace Beta

open MeasureTheory
open scoped Real
open D5.S3.Analytic.KummerRatio.BetaIntegral

private lemma monomial_mul_beta_density (r : ℝ) (n : ℕ) {t : ℝ} (ht : 0 < t) :
    t^n * (t^(r-1) * (1-t)^((1-r)-1)) =
      t^((r+(n:ℝ))-1) * (1-t)^((1-r)-1) := by
  rw [show r+(n:ℝ)-1 = (n:ℝ)+(r-1) by ring,
    Real.rpow_add ht, Real.rpow_natCast, mul_assoc]

private theorem intervalIntegrable_beta_moment {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (n : ℕ) :
    IntervalIntegrable (fun t : ℝ => t^n * (t^(r-1) * (1-t)^((1-r)-1))) volume 0 1 := by
  have hshift : 0 < r + (n : ℝ) := by positivity
  apply (intervalIntegrable_beta hshift (sub_pos.mpr hr₁)).congr
  intro t ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  exact (monomial_mul_beta_density r n ht.1).symm

private theorem beta_normalizing_integral_pos {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) :
    0 < ∫ t in (0:ℝ)..1, t^(r-1) * (1-t)^((1-r)-1) := by
  have hq : 0 < 1-r := sub_pos.mpr hr₁
  rw [integral_beta hr hq, show r + (1-r) = 1 by ring, Real.Gamma_one, div_one]
  exact mul_pos (Real.Gamma_pos_of_pos hr) (Real.Gamma_pos_of_pos hq)

/-- The raw moment of order `n` under the normalized beta density with shapes
`r` and `1-r`. The denominator is the integral of the density before normalization. -/
private theorem normalized_beta_moment {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (n : ℕ) :
    (∫ t in (0:ℝ)..1, t^n * (t^(r-1) * (1-t)^((1-r)-1))) /
        (∫ t in (0:ℝ)..1, t^(r-1) * (1-t)^((1-r)-1)) =
      (ascPochhammer ℝ n).eval r / (n.factorial : ℝ) := by
  have hq : 0 < 1-r := sub_pos.mpr hr₁
  have hshift : 0 < r + (n : ℝ) := by positivity
  have hmoment :
      (∫ t in (0:ℝ)..1, t^n * (t^(r-1) * (1-t)^((1-r)-1))) =
        ∫ t in (0:ℝ)..1, t^((r+(n:ℝ))-1) * (1-t)^((1-r)-1) := by
    apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
    intro t ht
    exact monomial_mul_beta_density r n ht.1
  have hfactorial : Real.Gamma (1 + (n : ℝ)) = (n.factorial : ℝ) := by
    rw [gamma_pochhammer zero_lt_one, Real.Gamma_one, mul_one]
    exact ascPochhammer_eval_one ℝ n
  rw [hmoment, integral_beta hshift hq, integral_beta hr hq,
    show r + (n:ℝ) + (1-r) = 1 + (n:ℝ) by ring,
    show r + (1-r) = 1 by ring,
    gamma_pochhammer hr, hfactorial, Real.Gamma_one, div_one]
  have hΓr := (Real.Gamma_pos_of_pos hr).ne'
  have hΓq := (Real.Gamma_pos_of_pos hq).ne'
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end Beta

/-! ## Beta averaging of the formal resolvent -/

namespace BetaMixture

noncomputable section

open Beta PowerSeries MeasureTheory
open private Functional RankOne.Poly dad operatorFunctional K constantCoeff_K
  coeff_inv_eq_dad_moment momentSeries rankOneSeries_mul_denominator rankOneSeries_eq_inv
  binomialSeries_eq_exp_log from
  D5.S3.Analytic.ChammamHermiteIndex.MomentOperators
open scoped BigOperators Real
open D5.S3.Analytic.ChammamCauchyPositivity (cauchyPower series series_cauchyPower)

private theorem coeff_subst_sum (f g : PowerSeries ℝ) (hg : constantCoeff g = 0)
    (n : ℕ) : coeff n (f.subst g) =
      ∑ j ∈ Finset.range (n + 1), coeff j f * coeff n (g ^ j) := by
  rw [coeff_subst' (HasSubst.of_constantCoeff_zero' hg)]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro j hj
  by_contra hout
  have hnj : n < j := by simpa [Finset.mem_range, not_lt] using hout
  have hz := coeff_of_lt_order n
    (lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hnj) (le_order_pow_of_constantCoeff_eq_zero j hg))
  exact hj (by dsimp only; rw [hz, mul_zero])

private theorem choose_neg_mul_sign (r : ℝ) (j : ℕ) :
    Ring.choose (-r) j * (-1 : ℝ) ^ j = Ring.multichoose r j := by
  rw [Ring.choose_neg', Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast]
  calc
    (-1 : ℝ) ^ j * Ring.multichoose r j * (-1) ^ j =
        ((-1 : ℝ) * (-1)) ^ j * Ring.multichoose r j := by rw [mul_pow]; ring
    _ = _ := by simp

private theorem multichoose_eq_pochhammer_div (r : ℝ) (j : ℕ) :
    Ring.multichoose r j = (ascPochhammer ℝ j).eval r / (j.factorial : ℝ) := by
  apply (eq_div_iff (by positivity : (j.factorial : ℝ) ≠ 0)).2
  simpa [nsmul_eq_mul, mul_comm, Polynomial.ascPochhammer_smeval_eq_eval,
    ← Polynomial.ascPochhammer_smeval_cast] using
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer r j

private theorem binomialSeries_neg_one_subst (g : PowerSeries ℝ) (hg : constantCoeff g = 0) :
    (binomialSeries ℝ (-1 : ℝ)).subst (-g) = (1 - g)⁻¹ := by
  have hsubst : HasSubst (-g) := HasSubst.of_constantCoeff_zero' (by simp [hg])
  have hproduct : binomialSeries ℝ (-1 : ℝ) * (1 + X) = (1 : PowerSeries ℝ) := by
    have hone : binomialSeries ℝ (1 : ℝ) = 1 + X := by
      simpa using (binomialSeries_nat (R := ℝ) (A := ℝ) 1)
    rw [← hone, ← binomialSeries_add, neg_add_cancel, binomialSeries_zero]
  have hne : constantCoeff (1 - g) ≠ 0 := by simp [hg]
  apply (eq_inv_iff_mul_eq_one hne).2
  have h := congrArg (substAlgHom hsubst (R := ℝ)) hproduct
  simp only [map_mul, map_add, map_one, substAlgHom_X, coe_substAlgHom] at h
  simpa only [sub_eq_add_neg] using h

private theorem coeff_binomialSeries_subst_neg_C_mul
    (r lam : ℝ) (g : PowerSeries ℝ) (hg : constantCoeff g = 0) (n : ℕ) :
    coeff n ((binomialSeries ℝ (-r)).subst (-(C lam * g))) =
      ∑ j ∈ Finset.range (n + 1), Ring.multichoose r j * (lam ^ j * coeff n (g ^ j)) := by
  rw [coeff_subst_sum _ _ (by simp [hg])]
  apply Finset.sum_congr rfl
  intro j _
  have hpow : (-(C lam * g)) ^ j = C (((-1 : ℝ) ^ j) * lam ^ j) * g ^ j := by
    rw [← neg_mul, ← map_neg, mul_pow, ← map_pow, neg_pow]
  rw [binomialSeries_coeff, smul_eq_mul, mul_one, hpow, coeff_C_mul,
    mul_assoc ((-1 : ℝ) ^ j), ← mul_assoc, choose_neg_mul_sign]

/-- Each resolvent coefficient is a polynomial of degree at most its index in λ. -/
private theorem coeff_inv_eq_sum (g : PowerSeries ℝ) (hg : constantCoeff g = 0) (lam : ℝ) (n : ℕ) :
    coeff n ((1 - C lam * g)⁻¹) =
      ∑ j ∈ Finset.range (n + 1), coeff n (g ^ j) * lam ^ j := by
  rw [← binomialSeries_neg_one_subst _ (by simp [hg]),
    coeff_binomialSeries_subst_neg_C_mul 1 lam g hg]
  simp [mul_comm]

/-- The unnormalized density for the beta distribution with shapes r and 1 − r. -/
private def betaDensity (r t : ℝ) : ℝ :=
  t ^ (r - 1) * (1 - t) ^ ((1 - r) - 1)

/-- Average against the beta density, divided by its mass. -/
private def betaAverage (r : ℝ) (f : ℝ → ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, f t * betaDensity r t) / (∫ t in (0 : ℝ)..1, betaDensity r t)

private theorem intervalIntegrable_beta_terms {r : ℝ} (hr : 0 < r) (hr₁ : r < 1)
    (g : PowerSeries ℝ) (n j : ℕ) :
    IntervalIntegrable (fun t => coeff n (g ^ j) * (t ^ j * betaDensity r t)) volume 0 1 :=
  (intervalIntegrable_beta_moment hr hr₁ j).const_mul _

private theorem beta_resolvent_integrand (r : ℝ) (g : PowerSeries ℝ)
    (hg : constantCoeff g = 0) (n : ℕ) (t : ℝ) :
    coeff n ((1 - C t * g)⁻¹) * betaDensity r t =
      ∑ j ∈ Finset.range (n + 1), coeff n (g ^ j) * (t ^ j * betaDensity r t) := by
  rw [coeff_inv_eq_sum g hg, Finset.sum_mul]
  simp only [mul_assoc]

/-- The normalized beta average of the resolvent has the coefficients of (1 − g)^(-r). -/
private theorem betaAverage_coeff_resolvent (g : PowerSeries ℝ) (hg : constantCoeff g = 0)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (n : ℕ) :
    betaAverage r (fun t => coeff n ((1 - C t * g)⁻¹)) =
      coeff n ((binomialSeries ℝ (-r)).subst (-g)) := by
  rw [betaAverage, show (fun t => coeff n ((1 - C t * g)⁻¹) * betaDensity r t) =
      (fun t => ∑ j ∈ Finset.range (n + 1), coeff n (g ^ j) * (t ^ j * betaDensity r t))
        from funext (beta_resolvent_integrand r g hg n)]
  have hpower := coeff_binomialSeries_subst_neg_C_mul r 1 g hg n
  simp only [map_one, one_mul, one_pow] at hpower
  rw [intervalIntegral.integral_finsetSum (fun j _ => intervalIntegrable_beta_terms hr hr₁ g n j),
    Finset.sum_div, hpower]
  apply Finset.sum_congr rfl
  intro j _
  rw [intervalIntegral.integral_const_mul, mul_div_assoc, multichoose_eq_pochhammer_div]
  rw [show (∫ t in (0 : ℝ)..1, t ^ j * betaDensity r t) /
      (∫ t in (0 : ℝ)..1, betaDensity r t) =
      (ascPochhammer ℝ j).eval r / (j.factorial : ℝ)
    from normalized_beta_moment hr hr₁ j]
  exact mul_comm _ _

private theorem intervalIntegrable_beta_resolvent (g : PowerSeries ℝ)
    (hg : constantCoeff g = 0) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (n : ℕ) :
    IntervalIntegrable (fun t => coeff n ((1 - C t * g)⁻¹) * betaDensity r t) volume 0 1 := by
  have hs := IntervalIntegrable.sum (Finset.range (n + 1))
    (fun j _ => intervalIntegrable_beta_terms hr hr₁ g n j)
  refine hs.congr ?_
  intro t _
  simpa only [Finset.sum_apply] using (beta_resolvent_integrand r g hg n t).symm

/-- The beta average of each DAD moment is the corresponding binomial coefficient after
substituting −K. -/
private theorem betaAverage_dad_moment (w : Functional) {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (n : ℕ) :
    betaAverage r (fun t => (operatorFunctional w (dad w t)).val (Polynomial.X ^ n)) =
      coeff n ((binomialSeries ℝ (-r)).subst (-K w)) := by
  rw [← betaAverage_coeff_resolvent (K w) (constantCoeff_K w) hr hr₁ n]
  unfold betaAverage
  congr 1
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  exact congrArg (· * betaDensity r t) (coeff_inv_eq_dad_moment w ht.1.le n).symm

/-- The linear functional with moments given by the coefficients of (1 − K)^(-r). -/
private def binomialFunctional (w : Functional) (r : ℝ) : RankOne.Poly →ₗ[ℝ] ℝ :=
  (Polynomial.basisMonomials ℝ).constr ℝ
    (fun n => coeff n ((binomialSeries ℝ (-r)).subst (-K w)))

@[simp] private theorem binomialFunctional_X_pow (w : Functional) (r : ℝ) (n : ℕ) :
    binomialFunctional w r (Polynomial.X ^ n) =
      coeff n ((binomialSeries ℝ (-r)).subst (-K w)) := by
  simpa only [binomialFunctional, Polynomial.coe_basisMonomials,
    Polynomial.monomial_one_right_eq_X_pow] using
    (Polynomial.basisMonomials ℝ).constr_basis ℝ
      (fun n => coeff n ((binomialSeries ℝ (-r)).subst (-K w))) n

/-- The weighted DAD functional is integrable on every polynomial and has the same
normalized average as the binomial functional. -/
private theorem betaAverage_dad_eq_binomialFunctional (w : Functional)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (p : RankOne.Poly) :
    IntervalIntegrable (fun t => (operatorFunctional w (dad w t)).val p * betaDensity r t)
        volume 0 1 ∧
      betaAverage r (fun t => (operatorFunctional w (dad w t)).val p) =
        binomialFunctional w r p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      have hadd :
          (fun t => (operatorFunctional w (dad w t)).val (p + q) * betaDensity r t) =
            (fun t => (operatorFunctional w (dad w t)).val p * betaDensity r t +
              (operatorFunctional w (dad w t)).val q * betaDensity r t) := by
        simp only [map_add, add_mul]
      refine ⟨hadd ▸ hp.1.add hq.1, ?_⟩
      rw [betaAverage, hadd, intervalIntegral.integral_add hp.1 hq.1, add_div, map_add]
      exact congrArg₂ (· + ·) hp.2 hq.2
  | monomial n c =>
      have hi : IntervalIntegrable
          (fun t => (operatorFunctional w (dad w t)).val (Polynomial.X ^ n) * betaDensity r t)
          volume 0 1 := by
        apply (intervalIntegrable_beta_resolvent (K w) (constantCoeff_K w) hr hr₁ n).congr
        intro t ht
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact congrArg (· * betaDensity r t) (coeff_inv_eq_dad_moment w ht.1.le n)
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
      simp only [map_smul, smul_eq_mul, mul_assoc]
      refine ⟨hi.const_mul c, ?_⟩
      rw [betaAverage]
      simp_rw [mul_assoc c]
      rw [intervalIntegral.integral_const_mul, mul_div_assoc, binomialFunctional_X_pow]
      exact congrArg (c * ·) (betaAverage_dad_moment w hr hr₁ n)

private theorem momentSeries_eq_inv (w : Functional) :
    momentSeries w = (1 - K w)⁻¹ := by
  have h := rankOneSeries_mul_denominator w 1
  simp only [sub_self, map_zero, zero_mul, sub_zero, mul_one] at h
  rw [← h, rankOneSeries_eq_inv, map_one, one_mul]

private theorem binomialSeries_subst_neg_eq_exp_subst (g : PowerSeries ℝ)
    (hg : constantCoeff g = 0) (r : ℝ) :
    (binomialSeries ℝ (-r)).subst (-g) =
      (exp ℝ).subst ((-r) • (log ℝ).subst (-g)) := by
  have hneg : HasSubst (-g) := HasSubst.of_constantCoeff_zero' (by simp [hg])
  have hlog : HasSubst (C (-r) * log ℝ) := HasSubst.of_constantCoeff_zero' (by simp)
  rw [binomialSeries_eq_exp_log, subst_comp_subst_apply hlog hneg, subst_mul hneg,
    subst_C]
  rw [Algebra.smul_def]
  rfl

private theorem logOf_exp_subst (g : PowerSeries ℝ) (hg : constantCoeff g = 0) :
    logOf ((exp ℝ).subst g) = g := by
  have hs := HasSubst.of_constantCoeff_zero' hg
  have hsub : ((exp ℝ - 1).subst g : PowerSeries ℝ) = (exp ℝ).subst g - 1 := by
    rw [subst_sub hs, ← coe_substAlgHom hs (R := ℝ), map_one]
  rw [logOf_eq, ← hsub, ← subst_comp_subst_apply HasSubst.exp_sub_one hs,
    subst_log_exp_sub_one, subst_X hs]

/-- The binomial series after substitution is the ordinary moment series of the
repository's formal Cauchy power. -/
private theorem binomialSeries_eq_series_cauchyPower (w : Functional) (r : ℝ) :
    (binomialSeries ℝ (-r)).subst (-K w) = series (cauchyPower w r) := by
  have hz : constantCoeff (-K w) = 0 := by simp
  have hconst : constantCoeff ((-1 : ℝ) • (log ℝ).subst (-K w)) = 0 := by
    rw [constantCoeff_smul, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero hz,
      constantCoeff_log, map_zero, smul_zero]
  have hlog : logOf (series w) = (-1 : ℝ) • (log ℝ).subst (-K w) := by
    change logOf (momentSeries w) = _
    rw [momentSeries_eq_inv w, ← binomialSeries_neg_one_subst _ (constantCoeff_K w),
      binomialSeries_subst_neg_eq_exp_subst _ (constantCoeff_K w),
      logOf_exp_subst _ hconst]
  rw [binomialSeries_subst_neg_eq_exp_subst _ (constantCoeff_K w), series_cauchyPower, hlog,
    smul_smul, mul_neg_one]

/-- For 0 < r < 1 the normalized beta mixture of the rank-one DAD functionals is
the formal Cauchy power of w on every real polynomial. -/
private theorem betaAverage_operatorFunctional_eq_cauchyPower (w : Functional)
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (p : RankOne.Poly) :
    betaAverage r (fun t => (operatorFunctional w (dad w t)).val p) =
      (cauchyPower w r).val p := by
  rw [(betaAverage_dad_eq_binomialFunctional w hr hr₁ p).2]
  suffices h : binomialFunctional w r = (cauchyPower w r).val from congrFun (congrArg DFunLike.coe h) p
  apply (Polynomial.basisMonomials ℝ).ext
  intro n
  simp only [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow,
    binomialFunctional_X_pow, binomialSeries_eq_series_cauchyPower]
  exact coeff_mk _ _

end

end BetaMixture

/-! ## Strict positivity of the Cauchy square -/

namespace CauchySquare

open private Hermite.moment Hermite.moment_odd from
  D5.S3.Analytic.ChammamHermiteIndex.MomentOperators

open MeasureTheory Polynomial Set
open D5.S3.Analytic.KummerRatio.BetaIntegral (integral_beta intervalIntegrable_beta)
open scoped BigOperators Real

noncomputable section

private abbrev Poly := Polynomial ℝ

/-- The ordinary Cauchy product of the normalized Hermite moment sequence with itself. -/
private def squareMoment (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), Hermite.moment k * Hermite.moment (n - k)

private def square : Poly →ₗ[ℝ] ℝ := (basisMonomials ℝ).constr ℝ squareMoment

@[simp] private theorem square_X_pow (n : ℕ) : square (X ^ n) = squareMoment n := by
  simpa [square, monomial_one_right_eq_X_pow] using
    (basisMonomials ℝ).constr_basis ℝ squareMoment n

@[simp] private theorem square_one : square 1 = 1 := by
  simpa [squareMoment, Hermite.moment] using square_X_pow 0

private theorem moment_even_gamma (n : ℕ) :
    Hermite.moment (2 * n) = Real.Gamma ((n : ℝ) + 1 / 2) / Real.Gamma (1 / 2) := by
  induction n with
  | zero =>
    rw [Nat.cast_zero, zero_add, div_self
      (Real.Gamma_pos_of_pos (by norm_num : 0 < (1 : ℝ) / 2)).ne']
    rfl
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 2 by omega, Hermite.moment, ih]
    push_cast
    rw [show (n : ℝ) + 1 + 1 / 2 = ((n : ℝ) + 1 / 2) + 1 by ring,
      Real.Gamma_add_one (by positivity)]
    ring

private theorem sum_range_pairs (f : ℕ → ℝ) (n : ℕ) :
    (∑ k ∈ Finset.range (2 * n), f k) =
      ∑ k ∈ Finset.range n, (f (2 * k) + f (2 * k + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private theorem squareMoment_even (n : ℕ) :
    squareMoment (2 * n) =
      ∑ k ∈ Finset.range (n + 1), Hermite.moment (2 * k) *
        Hermite.moment (2 * (n - k)) := by
  rw [squareMoment, Finset.sum_range_succ, sum_range_pairs, Finset.sum_range_succ]
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    rw [Hermite.moment_odd, zero_mul, add_zero, show 2 * n - 2 * k = 2 * (n - k) by omega]
  · simp

private theorem squareMoment_odd (n : ℕ) : squareMoment (2 * n + 1) = 0 := by
  unfold squareMoment
  apply Finset.sum_eq_zero
  intro k hk
  have hk' := Finset.mem_range.mp hk
  rcases Nat.even_or_odd' k with ⟨j, hj | hj⟩
  · rw [hj, show 2 * n + 1 - (2 * j) = 2 * (n - j) + 1 by omega,
      Hermite.moment_odd, mul_zero]
  · rw [hj, Hermite.moment_odd, zero_mul]

/-- Sign symmetrization at the square root of a nonnegative argument. -/
private def symmEval (p : Poly) (x : ℝ) : ℝ :=
  (p.eval (Real.sqrt x) + p.eval (-Real.sqrt x)) / 2

private theorem symmEval_even (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    symmEval (X ^ (2 * n)) x = x ^ n := by
  rw [symmEval, eval_pow, eval_pow, eval_X, eval_X, pow_mul, pow_mul,
    neg_sq, Real.sq_sqrt hx]
  ring

private theorem symmEval_odd (n : ℕ) (x : ℝ) :
    symmEval (X ^ (2 * n + 1)) x = 0 := by
  rw [symmEval, eval_pow, eval_pow, eval_X, eval_X, pow_succ, pow_succ, pow_mul, pow_mul, neg_sq]
  ring

private def gammaDensity (r : ℝ) : ℝ := Real.exp (-r) * r

private theorem gamma_integrable (n : ℕ) :
    IntegrableOn (fun r : ℝ => gammaDensity r * r ^ n) (Ioi 0) := by
  have h : 0 < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  have he : ((n + 1 : ℕ) : ℝ) + 1 - 1 = ((n + 1 : ℕ) : ℝ) := by ring
  simpa only [he, Real.rpow_natCast, pow_succ', gammaDensity, mul_assoc] using
    Real.GammaIntegral_convergent h

private theorem gamma_moment (n : ℕ) :
    (∫ r in Ioi (0 : ℝ), gammaDensity r * r ^ n) = ((n + 1).factorial : ℝ) := by
  rw [← Real.Gamma_nat_eq_factorial]
  have he : ((n + 1 : ℕ) : ℝ) + 1 - 1 = ((n + 1 : ℕ) : ℝ) := by ring
  rw [Real.Gamma_eq_integral (by positivity)]
  simp only [he, Real.rpow_natCast, pow_succ', gammaDensity, mul_assoc]

/-- The monomials after averaging the signed square root of a scaled Gamma(2) variable. -/
private def radial : Poly →ₗ[ℝ] Poly := (basisMonomials ℝ).constr ℝ fun n =>
  if Even n then ((n / 2 + 1).factorial : ℝ) • X ^ (n / 2) else 0

private theorem radial_X_pow (n : ℕ) :
    radial (X ^ n) = if Even n then ((n / 2 + 1).factorial : ℝ) • X ^ (n / 2) else 0 := by
  simpa [radial, monomial_one_right_eq_X_pow] using
    (basisMonomials ℝ).constr_basis ℝ
      (fun n => if Even n then ((n / 2 + 1).factorial : ℝ) • X ^ (n / 2) else 0) n

private theorem radial_even (n : ℕ) :
    radial (X ^ (2 * n)) = ((n + 1).factorial : ℝ) • X ^ n := by
  rw [radial_X_pow, ite_eq_left (even_two_mul n), show 2 * n / 2 = n by omega]

private theorem radial_odd (n : ℕ) : radial (X ^ (2 * n + 1)) = 0 := by
  rw [radial_X_pow, ite_eq_right (by simp)]

private theorem radial_integrable_eval (p : Poly) {v : ℝ} (hv : 0 ≤ v) :
    IntegrableOn (fun r : ℝ => gammaDensity r * symmEval p (v * r)) (Ioi 0) ∧
    (radial p).eval v = ∫ r in Ioi (0 : ℝ), gammaDensity r * symmEval p (v * r) := by
  have hpow (n : ℕ) :
      IntegrableOn (fun r : ℝ => gammaDensity r * symmEval (X ^ n) (v * r)) (Ioi 0) ∧
      (radial (X ^ n)).eval v =
        ∫ r in Ioi (0 : ℝ), gammaDensity r * symmEval (X ^ n) (v * r) := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have he (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
          gammaDensity r * symmEval (X ^ (2 * m)) (v * r) =
            v ^ m * (gammaDensity r * r ^ m) := by
        rw [symmEval_even m (mul_nonneg hv hr.le), mul_pow]
        ring
      have hi : IntegrableOn (fun r : ℝ => v ^ m * (gammaDensity r * r ^ m)) (Ioi 0) :=
        (gamma_integrable m).const_mul (v ^ m)
      refine ⟨hi.congr_fun (fun r hr => (he r hr).symm) measurableSet_Ioi, ?_⟩
      rw [radial_even, eval_smul, smul_eq_mul, eval_pow, eval_X,
        setIntegral_congr_fun measurableSet_Ioi he, integral_const_mul, gamma_moment, mul_comm]
    · simp [radial_odd, symmEval_odd]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have he : (fun r : ℝ => gammaDensity r * symmEval (p + q) (v * r)) =
        (fun r => gammaDensity r * symmEval p (v * r)) +
          (fun r => gammaDensity r * symmEval q (v * r)) := by
      funext r
      simp only [symmEval, eval_add, Pi.add_apply]
      ring
    rw [he, map_add, eval_add, hp.2, hq.2]
    exact ⟨hp.1.add hq.1, (integral_add' hp.1 hq.1).symm⟩
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul]
    have he : (fun r : ℝ => gammaDensity r * symmEval (a • X ^ n) (v * r)) =
        fun r => a * (gammaDensity r * symmEval (X ^ n) (v * r)) := by
      funext r
      simp only [symmEval, eval_smul, smul_eq_mul]
      ring
    rw [he, map_smul, eval_smul, smul_eq_mul, integral_const_mul, (hpow n).2]
    exact ⟨(hpow n).1.const_mul a, rfl⟩

private theorem radial_square_pos (p : Poly) (hp : p ≠ 0) {v : ℝ} (hv : 0 < v) :
    0 < (radial (p ^ 2)).eval v := by
  rw [(radial_integrable_eval (p ^ 2) hv.le).2]
  have hnon (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      0 ≤ gammaDensity r * symmEval (p ^ 2) (v * r) := by
    unfold gammaDensity symmEval
    simp only [eval_pow]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hr.le)
      (div_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (by norm_num))
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ hnon))
    (radial_integrable_eval (p ^ 2) hv.le).1).2
  apply IsOpen.measure_pos volume
  · exact (show Continuous (fun r : ℝ => gammaDensity r * symmEval (p ^ 2) (v * r)) by
      unfold gammaDensity symmEval
      fun_prop).isOpen_support.inter isOpen_Ioi
  · have hx : ∃ x : ℝ, 0 < x ∧ p.eval x ≠ 0 := by
      by_contra! h
      exact (Set.Ioi_infinite (0 : ℝ)).not_finite
        ((finite_setOfPred_isRoot hp).subset (fun x hx => h x hx))
    obtain ⟨x, hx, hxroot⟩ := hx
    have hr : 0 < x ^ 2 / v := div_pos (sq_pos_of_pos hx) hv
    refine ⟨x ^ 2 / v, ?_, hr⟩
    rw [Function.mem_support]
    have hs : Real.sqrt (v * (x ^ 2 / v)) = x := by
      rw [show v * (x ^ 2 / v) = x ^ 2 by field_simp, Real.sqrt_sq hx.le]
    unfold gammaDensity symmEval
    simp only [hs, eval_pow]
    exact (mul_pos (mul_pos (Real.exp_pos _) hr)
      (div_pos (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hxroot) (sq_nonneg _))
        (by norm_num))).ne'

private def betaDensity (a b t : ℝ) : ℝ := t ^ (a - 1) * (1 - t) ^ (b - 1)

private theorem mixed_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (k l : ℕ) :
    (∫ t in (0 : ℝ)..1, (t ^ k * (1 - t) ^ l) * betaDensity a b t) =
      Real.Gamma (a + k) * Real.Gamma (b + l) / Real.Gamma ((a + k) + (b + l)) := by
  rw [← integral_beta (by positivity : 0 < a + (k : ℝ))
    (by positivity : 0 < b + (l : ℝ))]
  apply intervalIntegral.integral_congr_Ioo_of_le zero_le_one
  intro t ht
  dsimp only [betaDensity]
  rw [show a + (k : ℝ) - 1 = (k : ℝ) + (a - 1) by ring,
    show b + (l : ℝ) - 1 = (l : ℝ) + (b - 1) by ring,
    Real.rpow_add ht.1, Real.rpow_add (sub_pos.mpr ht.2),
    Real.rpow_natCast, Real.rpow_natCast]
  ring

private theorem uniform_mixed (k l : ℕ) :
    (∫ t in (0 : ℝ)..1, t ^ k * (1 - t) ^ l) =
      (k.factorial : ℝ) * l.factorial / (k + l + 1).factorial := by
  simpa only [betaDensity, sub_self, Real.rpow_zero, mul_one, add_comm (1 : ℝ),
    show (k : ℝ) + 1 + ((l : ℝ) + 1) = ((k + l + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial] using mixed_beta zero_lt_one zero_lt_one k l

private theorem uniform_pow (x y : ℝ) (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (t * x + (1 - t) * y) ^ n) =
      (∑ k ∈ Finset.range (n + 1), x ^ k * y ^ (n - k)) / ((n : ℝ) + 1) := by
  have hexpand (t : ℝ) : (t * x + (1 - t) * y) ^ n =
      ∑ k ∈ Finset.range (n + 1),
        (x ^ k * y ^ (n - k) * n.choose k) * (t ^ k * (1 - t) ^ (n - k)) := by
    rw [add_pow]
    apply Finset.sum_congr rfl
    intro k _
    rw [mul_pow, mul_pow]
    ring
  simp_rw [hexpand]
  rw [intervalIntegral.integral_finsetSum, Finset.sum_div]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hchoose :
        (n.choose k : ℝ) * k.factorial * (n - k).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hk'
    rw [intervalIntegral.integral_const_mul, uniform_mixed,
      Nat.add_sub_of_le hk', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
    calc
      _ = x ^ k * y ^ (n - k) *
          (((n.choose k : ℝ) * k.factorial * (n - k).factorial) /
            (((n : ℝ) + 1) * n.factorial)) := by ring
      _ = _ := by rw [hchoose]; field_simp
  · intro k _
    exact (show Continuous (fun t : ℝ =>
        (x ^ k * y ^ (n - k) * n.choose k) * (t ^ k * (1 - t) ^ (n - k))) by
      fun_prop).intervalIntegrable 0 1

private def mix (u t : ℝ) : ℝ := t * u + (1 - t) * (1 - u)

private def uniformPoly (n : ℕ) : Poly :=
  (1 / ((n : ℝ) + 1)) • ∑ k ∈ Finset.range (n + 1), X ^ k * (1 - X) ^ (n - k)

/-- Average evaluation between `u` and `1-u`, as a polynomial in `u`. -/
private def uniform : Poly →ₗ[ℝ] Poly := (basisMonomials ℝ).constr ℝ uniformPoly

private theorem uniform_X_pow (n : ℕ) : uniform (X ^ n) = uniformPoly n := by
  simpa [uniform, monomial_one_right_eq_X_pow] using
    (basisMonomials ℝ).constr_basis ℝ uniformPoly n

private theorem continuous_mix_eval (p : Poly) (u : ℝ) :
    Continuous (fun t => p.eval (mix u t)) := by
  exact p.continuous.comp (by unfold mix; fun_prop)

private theorem uniform_eval (p : Poly) (u : ℝ) :
    (uniform p).eval u = ∫ t in (0 : ℝ)..1, p.eval (mix u t) := by
  have hpow (n : ℕ) :
      (uniform (X ^ n)).eval u = ∫ t in (0 : ℝ)..1, (mix u t) ^ n := by
    unfold mix
    rw [uniform_X_pow, uniformPoly, uniform_pow, eval_smul, smul_eq_mul]
    simp only [eval_finsetSum, eval_mul, eval_pow, eval_X, eval_sub, eval_one]
    ring
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, eval_add, hp, hq]
    exact (intervalIntegral.integral_add ((continuous_mix_eval p u).intervalIntegrable 0 1)
      ((continuous_mix_eval q u).intervalIntegrable 0 1)).symm
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul]
    simp only [eval_smul, smul_eq_mul, eval_pow, eval_X]
    rw [hpow, intervalIntegral.integral_const_mul]

private def arcsine : ℝ → ℝ := betaDensity (1 / 2) (1 / 2)

private def normalizer : ℝ := Real.Gamma (1 / 2) ^ 2

private theorem normalizer_pos : 0 < normalizer := by
  exact pow_pos (Real.Gamma_pos_of_pos (by norm_num)) _

private theorem arcsine_integrable (p : Poly) :
    IntervalIntegrable (fun u => p.eval u * arcsine u) volume 0 1 :=
  (intervalIntegrable_beta (by norm_num : 0 < (1 : ℝ) / 2)
    (by norm_num : 0 < (1 : ℝ) / 2)).continuousOn_mul p.continuous.continuousOn

private def arcsineAverage : Poly →ₗ[ℝ] ℝ where
  toFun p := (∫ u in (0 : ℝ)..1, p.eval u * arcsine u) / normalizer
  map_add' p q := by
    simp only [eval_add, add_mul, intervalIntegral.integral_add (arcsine_integrable p)
      (arcsine_integrable q), add_div]
  map_smul' a p := by
    simp only [eval_smul, smul_eq_mul, mul_assoc, intervalIntegral.integral_const_mul,
      RingHom.id_apply, mul_div_assoc]

private theorem arcsineAverage_mixed (k l : ℕ) :
    arcsineAverage (X ^ k * (1 - X) ^ l) =
      Real.Gamma ((k : ℝ) + 1 / 2) * Real.Gamma ((l : ℝ) + 1 / 2) /
        ((k + l).factorial * normalizer) := by
  change (∫ u in (0 : ℝ)..1, (X ^ k * (1 - X) ^ l : Poly).eval u * arcsine u) /
    normalizer = _
  simp only [arcsine, eval_mul, eval_pow, eval_X, eval_sub, eval_one]
  rw [mixed_beta (by norm_num : 0 < (1 : ℝ) / 2) (by norm_num : 0 < (1 : ℝ) / 2),
    show (1 / 2 + (k : ℝ)) + (1 / 2 + (l : ℝ)) = ((k + l : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial, div_div, add_comm (1 / 2 : ℝ) (k : ℝ),
    add_comm (1 / 2 : ℝ) (l : ℝ)]

private theorem mixed_squareMoment (n : ℕ) :
    arcsineAverage (uniform (radial (X ^ n))) = squareMoment n := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · simp only [radial_even, map_smul, uniform_X_pow, uniformPoly, smul_eq_mul,
      ← mul_assoc, squareMoment_even, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [arcsineAverage_mixed, moment_even_gamma, moment_even_gamma]
    have hk' : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Nat.add_sub_of_le hk', Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, normalizer]
    have hΓ : Real.Gamma (1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hfac : (m.factorial : ℝ) ≠ 0 := by positivity
    have hm : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp
  · rw [radial_odd, map_zero, map_zero, squareMoment_odd]

private theorem square_eq_average : square = arcsineAverage.comp (uniform.comp radial) := by
  apply (basisMonomials ℝ).ext
  intro n
  change square (monomial n 1) = arcsineAverage (uniform (radial (monomial n 1)))
  rw [monomial_one_right_eq_X_pow, square_X_pow]
  exact (mixed_squareMoment n).symm

private theorem uniform_radial_square_pos (p : Poly) (hp : p ≠ 0)
    {u : ℝ} (hu : u ∈ Ioo (0 : ℝ) 1) :
    0 < (uniform (radial (p ^ 2))).eval u := by
  rw [uniform_eval]
  apply intervalIntegral.integral_pos zero_lt_one
    (continuous_mix_eval (radial (p ^ 2)) u).continuousOn
  · intro t ht
    exact (radial_square_pos p hp
      (add_pos_of_pos_of_nonneg (mul_pos ht.1 hu.1)
        (mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hu.2.le)))).le
  · refine ⟨1 / 2, by constructor <;> norm_num, radial_square_pos p hp ?_⟩
    exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) hu.1)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr hu.2.le))

/-- Chammam, arXiv:2611.33244v1, Theorem 7.1(i), for the ordinary Cauchy square. -/
private theorem square_strictly_positive (p : Poly) (hp : p ≠ 0) : 0 < square (p ^ 2) := by
  rw [square_eq_average]
  apply div_pos _ normalizer_pos
  let q := uniform (radial (p ^ 2))
  change 0 < ∫ u in (0 : ℝ)..1, q.eval u * arcsine u
  have hpos (u : ℝ) (hu : u ∈ Ioo (0 : ℝ) 1) : 0 < q.eval u * arcsine u :=
    mul_pos (uniform_radial_square_pos p hp hu)
      (mul_pos (Real.rpow_pos_of_pos hu.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hu.2) _))
  rw [intervalIntegral.integral_of_le zero_le_one, ← restrict_Ioo_eq_restrict_Ioc]
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun u hu => (hpos u hu).le)) ?_).2
  · have hs : Ioo (0 : ℝ) 1 ⊆ Function.support (fun u => q.eval u * arcsine u) :=
      fun u hu => (hpos u hu).ne'
    rw [inter_eq_right.mpr hs]
    rw [Real.volume_Ioo]
    norm_num
  · rw [IntegrableOn, restrict_Ioo_eq_restrict_Ioc]
    exact (arcsine_integrable q).1

end
end CauchySquare

/-! ## Positivity for exponents in the closed interval -/

namespace Positivity

noncomputable section

open Set MeasureTheory Filter
open scoped BigOperators Topology Real
open Polynomial (X)
open D5.S3.Analytic.ChammamCauchyPositivity
open private dad operatorFunctional Hermite.Poly RankOne.a RankOne.Positive
  RankOne.dad_polynomial_square_nonneg Resolvent.K Resolvent.coeff_inv_eq_dad_moment
  Resolvent.coeff_inv_one_sub_C_mul_K Resolvent.constantCoeff_K
  Resolvent.constantCoeff_momentSeries Resolvent.momentSeries Resolvent.rankOneSeries
  Resolvent.rankOneSeries_mul_denominator from
  D5.S3.Analytic.ChammamHermiteIndex.MomentOperators
open BetaMixture (betaAverage betaDensity)

private theorem functional_ext_series {u v : Functional} (h : series u = series v) : u = v := by
  apply Subtype.ext
  apply (Polynomial.basisMonomials ℝ).ext
  intro n
  simpa [series, D5.S3.Analytic.ChammamCauchyPositivity.moment, Polynomial.coe_basisMonomials,
    Polynomial.monomial_one_right_eq_X_pow] using congrArg (PowerSeries.coeff n) h

private theorem series_cauchyPower_two (w : Functional) :
    series (cauchyPower w 2) = series w * series w := by
  have hconst : (series w).constantCoeff = 1 := by
    exact Resolvent.constantCoeff_momentSeries w
  let log := PowerSeries.logOf (series w)
  have hlog : PowerSeries.HasSubst log :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (PowerSeries.constantCoeff_logOf hconst)
  have hexp : (PowerSeries.exp ℝ).subst log = series w := by
    have h : PowerSeries.HasSubst (series w - 1) :=
      PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [hconst])
    change (PowerSeries.exp ℝ).subst (PowerSeries.logOf (series w)) = series w
    rw [PowerSeries.logOf_eq,
      ← PowerSeries.subst_comp_subst_apply PowerSeries.HasSubst.log h,
      PowerSeries.subst_exp_log, PowerSeries.subst_add h, PowerSeries.subst_X h,
      ← PowerSeries.coe_substAlgHom h (R := ℝ), map_one, add_sub_cancel]
  have hscale : PowerSeries.HasSubst ((2 : ℝ) • (PowerSeries.X : PowerSeries ℝ)) :=
    PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)
  rw [← hexp, ← PowerSeries.subst_mul hlog]
  have hsquare := PowerSeries.exp_mul_exp_eq_exp_add (1 : ℝ) 1
  simp only [PowerSeries.rescale_one, RingHom.id_apply,
    show (1 : ℝ) + 1 = 2 by norm_num] at hsquare
  rw [hsquare, PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply hscale hlog,
    PowerSeries.subst_smul hlog, PowerSeries.subst_X hlog]
  exact series_cauchyPower w 2

/-- The zeroth Cauchy power is evaluation at zero. -/
private theorem cauchyPower_zero_eq_dirac (w : Functional) : cauchyPower w 0 = dirac 0 := by
  apply functional_ext_series
  rw [series_cauchyPower, zero_smul, PowerSeries.subst_zero_eq_C_constantCoeff,
    PowerSeries.constantCoeff_exp, map_one]
  ext n
  cases n <;> simp [series, D5.S3.Analytic.ChammamCauchyPositivity.moment, dirac]

/-- On the closed λ interval the rank-one functional is continuous on each polynomial. -/
private theorem continuousOn_operatorFunctional (w : Functional) (p : Hermite.Poly) :
    ContinuousOn (fun x => (operatorFunctional w (dad w x)).val p) (Icc 0 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [map_add, Pi.add_def] using hp.add hq
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul]
    have h : ContinuousOn (fun x : ℝ =>
        ∑ j ∈ Finset.range (n + 1), PowerSeries.coeff n (Resolvent.K w ^ j) * x ^ j)
        (Icc 0 1) :=
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_id.pow j)).continuousOn
    have hconst : ContinuousOn (fun _ : ℝ => a) (Icc 0 1) := continuousOn_const
    refine (hconst.mul h).congr ?_
    intro x hx
    simp only [Pi.mul_apply, map_smul, smul_eq_mul,
      ← Resolvent.coeff_inv_eq_dad_moment w hx.1 n,
      BetaMixture.coeff_inv_eq_sum _ (Resolvent.constantCoeff_K w)]

private theorem operatorFunctional_dad_one (w : Functional) :
    (operatorFunctional w (dad w 1)).val = w.val := by
  apply (Polynomial.basisMonomials ℝ).ext
  intro n
  simp only [Polynomial.coe_basisMonomials, Polynomial.monomial_one_right_eq_X_pow]
  rw [← Resolvent.coeff_inv_eq_dad_moment w zero_le_one,
    Resolvent.coeff_inv_one_sub_C_mul_K]
  have h := Resolvent.rankOneSeries_mul_denominator w 1
  simp only [sub_self, map_zero, zero_mul, sub_zero, mul_one] at h
  simpa only [Resolvent.rankOneSeries, Resolvent.momentSeries,
    PowerSeries.coeff_mk, RankOne.a] using congrArg (PowerSeries.coeff n) h

private theorem weighted_integral_pos {f weight : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 1))
    (hf_nonneg : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ f x)
    (hf_one : 0 < f 1)
    (hweight : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < weight x)
    (hint : IntervalIntegrable (fun x => f x * weight x) volume 0 1) :
    0 < ∫ x in (0 : ℝ)..1, f x * weight x := by
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  have hwithin : ContinuousWithinAt f (Icc 0 1) 1 := hf 1 (by simp)
  have hnear : ∀ᶠ x in 𝓝[<] (1 : ℝ), 0 < f x := by
    have hnhds : 𝓝[<] (1 : ℝ) ≤ 𝓝[Icc 0 1] 1 := by
      rw [← nhdsWithin_Ico_eq_nhdsLT (show (0 : ℝ) < 1 by exact zero_lt_one)]
      exact nhdsWithin_mono _ Ico_subset_Icc_self
    exact (hwithin.mono_left hnhds).eventually (lt_mem_nhds hf_one)
  obtain ⟨a, ha, hpositive⟩ := mem_nhdsLT_iff_exists_Ioo_subset.mp hnear
  have hAE : 0 ≤ᵐ[volume.restrict (uIoc (0 : ℝ) 1)] (fun x => f x * weight x) := by
    rw [EventuallyLE, uIoc_of_le hle]
    refine ae_restrict_of_ae_eq_of_ae_restrict Ioo_ae_eq_Ioc ?_
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Filter.Eventually.of_forall fun x hx => mul_nonneg (hf_nonneg x hx) (hweight x hx).le
  apply (intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hAE hint).2
  refine ⟨zero_lt_one, ?_⟩
  have hsub : Ioo (max a 0) 1 ⊆ Function.support (fun x => f x * weight x) ∩ Ioc 0 1 := by
    intro x hx
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_lt (le_max_right a 0) hx.1, hx.2⟩
    have hxpos : 0 < f x := hpositive ⟨lt_of_le_of_lt (le_max_left a 0) hx.1, hx.2⟩
    exact ⟨(mul_pos hxpos (hweight x hx01)).ne', Ioo_subset_Ioc_self hx01⟩
  exact (Measure.measure_Ioo_pos volume |>.2 (max_lt ha zero_lt_one)).trans_le (measure_mono hsub)

private theorem cauchyPower_strictly_positive_of_beta (w : Functional)
    (hw : ∀ p : Hermite.Poly, p ≠ 0 → 0 < w.val (p ^ 2))
    {r : ℝ} (hr : 0 < r) (hr₁ : r < 1) (p : Hermite.Poly) (hp : p ≠ 0) :
    0 < (cauchyPower w r).val (p ^ 2) := by
  have hw_nonneg : RankOne.Positive w := by
    intro q
    by_cases hq : q = 0
    · simp [hq]
    · exact (hw q hq).le
  rw [← BetaMixture.betaAverage_operatorFunctional_eq_cauchyPower w hr hr₁, betaAverage]
  apply div_pos _ (Beta.beta_normalizing_integral_pos hr hr₁)
  refine weighted_integral_pos (continuousOn_operatorFunctional w (p ^ 2))
    (fun x _ => RankOne.dad_polynomial_square_nonneg hw_nonneg x p)
    (by rw [operatorFunctional_dad_one]; exact hw p hp) ?_ ?_
  · intro x hx
    exact mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (sub_pos.mpr hx.2) _)
  · exact (BetaMixture.betaAverage_dad_eq_binomialFunctional w hr hr₁ (p ^ 2)).1


end

end Positivity

end D5.S3.Analytic.ChammamHermiteIndex
