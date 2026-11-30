/- GID: D5/S3/Analytic/Interpolation/PortExceptionalCenterOrder
   generality: G
   mirror-B: D5/B/S3/Analytic/Interpolation/PortExceptionalCenterOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Normed.Algebra.MatrixExponential, mathlib/module/Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral]
   utility: none
   digest: Laguerre factorization and fifth-order resolvent separation for matched port heat. -/

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Exceptional centers of the coalescing port heat construction

The factorial Laplace numerator controls the multiplicity at a positive shifted
center. A generalized Laguerre polynomial gives an exact power factorization.

For two hidden vertices, the positive Laguerre times give two complete
unit-mass triangles with equal sampled heat at the sole port. With the
stationary mode removed, their port resolvents differ at fifth order.
-/

noncomputable section

open Polynomial MeasureTheory Set Filter
open scoped BigOperators Topology Matrix

namespace PortExceptionalCenterOrder

/-- The numerator after clearing the denominator of the Laplace transform
of a polynomial with zero constant coefficient. The input is the sequence
of coefficients starting at the linear term. -/
def factorialLaplacePolynomial (n : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (c k * ((k + 1).factorial : ℝ)) * X ^ (n - k)

private theorem laplaceMonomial {b : ℝ} (hb : 0 < b) (j : ℕ) :
    (∫ t : ℝ in Ioi 0, t ^ j * Real.exp (-(b * t))) =
      (j.factorial : ℝ) / b ^ (j + 1) := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi hj hb
  simp only [add_sub_cancel_right, Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at h
  rw [← Nat.cast_succ, Real.rpow_natCast, one_div_pow] at h
  simpa only [one_div_mul_eq_div] using h

private theorem integrableLaplaceMonomial {b : ℝ} (hb : 0 < b) (j : ℕ) :
    IntegrableOn (fun t : ℝ => t ^ j * Real.exp (-(b * t))) (Ioi 0) := by
  have hj : (-1 : ℝ) < (j : ℝ) := by
    have h : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  simpa only [Real.rpow_natCast, Real.rpow_one, neg_mul] using
    (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) hj zero_lt_one hb)

/-- The factorial numerator represents the actual real Laplace integral. -/
theorem laplace_eq_factorialLaplacePolynomial (n : ℕ) (c : ℕ → ℝ)
    {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0,
      (∑ k ∈ Finset.range (n + 1), c k * t ^ (k + 1)) * Real.exp (-(b * t))) =
      (factorialLaplacePolynomial n c).eval b / b ^ (n + 2) := by
  simp only [Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun k _ => (integrableLaplaceMonomial hb (k + 1)).const_mul (c k))]
  simp only [integral_const_mul, laplaceMonomial hb, factorialLaplacePolynomial,
    eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 2 = (n - k) + (k + 1 + 1) by omega, pow_add b (n - k) (k + 1 + 1)]
  field_simp [hb.ne'] <;> ring

/-- Apply the finite factorial transform to any polynomial with zero
constant coefficient and degree at most n+1. -/
theorem polynomial_laplace_eq (n : ℕ) (p : ℝ[X])
    (hp : p.natDegree ≤ n + 1) (hzero : p.coeff 0 = 0) {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0, p.eval t * Real.exp (-(b * t))) =
      (factorialLaplacePolynomial n (fun k => p.coeff (k + 1))).eval b / b ^ (n + 2) := by
  rw [← laplace_eq_factorialLaplacePolynomial n _ hb]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t _
  dsimp only
  rw [Polynomial.eval_eq_sum_range' (p := p) (n := n + 2) (by omega) t,
    Finset.sum_range_succ']
  simp [hzero]

theorem factorialLaplacePolynomial_natDegree_le (n : ℕ) (c : ℕ → ℝ) :
    (factorialLaplacePolynomial n c).natDegree ≤ n := by
  unfold factorialLaplacePolynomial
  apply natDegree_sum_le_of_forall_le
  intro k _
  exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.sub_le _ _)

theorem factorialLaplacePolynomial_eval_zero (n : ℕ) (c : ℕ → ℝ) :
    (factorialLaplacePolynomial n c).eval 0 = c n * ((n + 1).factorial : ℝ) := by
  simp only [factorialLaplacePolynomial, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X]
  rw [Finset.sum_eq_single_of_mem n (Finset.mem_range.mpr n.lt_succ_self)]
  · simp
  · intro k hk hne
    have hk' : k < n := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hne
    rw [zero_pow (show n - k ≠ 0 by omega), mul_zero]

/-- A nonzero coefficient of the highest time power gives a nonzero Laplace
numerator of degree at most n, so its root multiplicity is at most n. -/
theorem factorialLaplacePolynomial_rootMultiplicity_le
    (n : ℕ) (c : ℕ → ℝ) (hc : c n ≠ 0) (b : ℝ) :
    (factorialLaplacePolynomial n c).rootMultiplicity b ≤ n := by
  let p := factorialLaplacePolynomial n c
  have hp : p ≠ 0 := by
    intro h
    have hz := factorialLaplacePolynomial_eval_zero n c
    change p.eval 0 = _ at hz
    rw [h, eval_zero] at hz
    exact (mul_ne_zero hc (by positivity)) hz.symm
  have hd := (monic_X_sub_C b).pow (p.rootMultiplicity b)
  have h := hd.natDegree_le_of_dvd hp (pow_rootMultiplicity_dvd p b)
  have h' : p.rootMultiplicity b ≤ p.natDegree := by
    simpa only [(monic_X_sub_C b).natDegree_pow, natDegree_X_sub_C, Nat.mul_one] using h
  exact h'.trans (factorialLaplacePolynomial_natDegree_le n c)

/-- On the positive half-line the numerator's root multiplicity gives the
factorization of the actual integral, with a continuous nonzero cofactor. -/
theorem laplace_factor_at_root (n : ℕ) (c : ℕ → ℝ)
    (hp : factorialLaplacePolynomial n c ≠ 0) {b : ℝ} (hb : 0 < b) :
    ∃ g : ℝ → ℝ, ContinuousAt g b ∧ g b ≠ 0 ∧
      ∀ x > 0, (∫ t : ℝ in Ioi 0,
        (∑ k ∈ Finset.range (n + 1), c k * t ^ (k + 1)) * Real.exp (-(x * t))) =
        (x - b) ^ (factorialLaplacePolynomial n c).rootMultiplicity b * g x := by
  let p := factorialLaplacePolynomial n c
  let q := p /ₘ (X - C b) ^ p.rootMultiplicity b
  refine ⟨fun x => q.eval x / x ^ (n + 2), ?_,
    div_ne_zero (eval_divByMonic_pow_rootMultiplicity_ne_zero b hp) (pow_ne_zero _ hb.ne'), ?_⟩
  · exact q.continuous.continuousAt.div (by fun_prop) (pow_ne_zero _ hb.ne')
  · intro x hx
    rw [laplace_eq_factorialLaplacePolynomial n c hx]
    change p.eval x / x ^ (n + 2) = _
    have h := congrArg (Polynomial.eval x) (pow_mul_divByMonic_rootMultiplicity_eq p b)
    simp only [eval_mul, eval_pow, eval_sub, eval_X, eval_C] at h
    rw [← h]
    exact mul_div_assoc _ _ _

/-- The coefficient of t^(k+1) in t L_n^(1)(center * t). -/
def laguerreCoefficient (n : ℕ) (center : ℝ) (k : ℕ) : ℝ :=
  ((n + 1).choose (k + 1) : ℝ) * (-center) ^ k / (k.factorial : ℝ)

/-- The Laplace numerator for the order-one generalized Laguerre family
factors as a pure power at the prescribed center. -/
theorem factorialLaplacePolynomial_laguerre (n : ℕ) (center : ℝ) :
    factorialLaplacePolynomial n (laguerreCoefficient n center) =
      C ((n : ℝ) + 1) * (X - C center) ^ n := by
  rw [factorialLaplacePolynomial, sub_eq_add_neg, add_comm X, ← map_neg,
    add_pow, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hchoose : ((n : ℝ) + 1) * (n.choose k : ℝ) =
      ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n k
  have hfact : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ k
  have hcoeff : laguerreCoefficient n center k * ((k + 1).factorial : ℝ) =
      ((n : ℝ) + 1) * (n.choose k : ℝ) * (-center) ^ k := by
    rw [hfact, hchoose, laguerreCoefficient]
    field_simp [show (k.factorial : ℝ) ≠ 0 by positivity] <;> ring
  rw [hcoeff]
  simp only [map_mul, map_pow, C_eq_natCast]
  ring

theorem laplace_weighted_laguerre (n : ℕ) (center : ℝ) {b : ℝ} (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0, (∑ k ∈ Finset.range (n + 1),
      laguerreCoefficient n center k * t ^ (k + 1)) * Real.exp (-(b * t))) =
      ((n : ℝ) + 1) * (b - center) ^ n / b ^ (n + 2) := by
  rw [laplace_eq_factorialLaplacePolynomial n _ hb, factorialLaplacePolynomial_laguerre]
  simp

theorem laguerre_exceptional_multiplicity (n : ℕ) (center : ℝ) :
    (factorialLaplacePolynomial n (laguerreCoefficient n center)).rootMultiplicity center = n := by
  have h : C ((n : ℝ) + 1) ≠ 0 := C_ne_zero.mpr (by positivity)
  rw [factorialLaplacePolynomial_laguerre, rootMultiplicity_mul_X_sub_C_pow h,
    rootMultiplicity_C, zero_add]

/-- The two positive Laguerre sample times at the unit shifted center. -/
def firstTime : ℝ := 3 - Real.sqrt 3
def secondTime : ℝ := 3 + Real.sqrt 3

private theorem sample_sum : firstTime + secondTime = 6 := by
  unfold firstTime secondTime
  ring

private theorem sample_product : firstTime * secondTime = 6 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  unfold firstTime secondTime
  nlinarith only [hs]

theorem sample_times_ordered : 0 < firstTime ∧ firstTime < secondTime := by
  have h : Real.sqrt 3 < 3 := (Real.sqrt_lt' (by norm_num : (0 : ℝ) < 3)).2 (by norm_num)
  have hp := Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 3)
  unfold firstTime secondTime
  exact ⟨sub_pos.mpr h, by linarith⟩

theorem scaled_sample_times_ordered {center : ℝ} (hc : 0 < center) :
    0 < firstTime / center ∧ firstTime / center < secondTime / center :=
  ⟨div_pos sample_times_ordered.1 hc,
    div_lt_div_of_pos_right sample_times_ordered.2 hc⟩

theorem cubic_sample_laplace {center b : ℝ} (hc : 0 < center) (hb : 0 < b) :
    (∫ t : ℝ in Ioi 0,
      t * (t - firstTime / center) * (t - secondTime / center) * Real.exp (-(b * t))) =
      6 * (b - center) ^ 2 / (center ^ 2 * b ^ 4) := by
  have heval (t : ℝ) :
      t * (t - firstTime / center) * (t - secondTime / center) =
        (2 / center ^ 2) *
          ∑ k ∈ Finset.range 3, laguerreCoefficient 2 center k * t ^ (k + 1) := by
    calc
      _ = t ^ 3 - (firstTime + secondTime) / center * t ^ 2 +
          (firstTime * secondTime) / center ^ 2 * t := by
        field_simp [hc.ne'] <;> ring
      _ = _ := by
        rw [sample_sum, sample_product]
        norm_num [Finset.sum_range_succ, laguerreCoefficient, Nat.choose, Nat.factorial_succ]
        field_simp [hc.ne'] <;> ring
  calc
    _ = (2 / center ^ 2) * (∫ t : ℝ in Ioi 0, (∑ k ∈ Finset.range 3,
          laguerreCoefficient 2 center k * t ^ (k + 1)) * Real.exp (-(b * t))) := by
      rw [← integral_const_mul]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      dsimp only
      rw [heval t, mul_assoc]
    _ = _ := by
      have h := laplace_weighted_laguerre 2 center hb
      norm_num at h
      rw [h]
      field_simp [hc.ne', hb.ne'] <;> ring

/-- Common positive residue mass of the odd and even laws for the three
nodes 1, x, y in the exponential sampling variable. -/
def residueMass (x y : ℝ) : ℝ := (1 + x) * (1 + y)

private theorem residueMass_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    0 < residueMass x y := by unfold residueMass; positivity

/-- The scalar heat gap from the coefficients of (Y-1)(Y-x)(Y-y). -/
def scalarHeatGap (x y a ε t : ℝ) : ℝ :=
  Real.exp (-(a * t)) *
    ((Real.exp (-(ε * t)) - 1) * (Real.exp (-(ε * t)) - x) *
      (Real.exp (-(ε * t)) - y)) / residueMass x y

/-- Signed reciprocal difference of the two laws at shifted center b.
The odd rates belong to the plus law. -/
def scalarResolventGap (x y b ε : ℝ) : ℝ :=
  ((x + y + x * y) / (b + ε) + 1 / (b + 3 * ε) -
    x * y / b - (1 + x + y) / (b + 2 * ε)) / residueMass x y

private theorem scalarResolventGap_clear (x y : ℝ) {b ε : ℝ}
    (hb : 0 < b) (hε : 0 < ε) :
    scalarResolventGap x y b ε =
      ε * (-6 * ε ^ 2 + 2 * ε * ((1 - x) + (1 - y)) * (b + 3 * ε) -
        (1 - x) * (1 - y) * (b + 2 * ε) * (b + 3 * ε)) /
        (residueMass x y * (b * (b + ε) * (b + 2 * ε) * (b + 3 * ε))) := by
  have hb1 : b + ε ≠ 0 := by positivity
  have hb2 : b + 2 * ε ≠ 0 := by positivity
  have hb3 : b + 3 * ε ≠ 0 := by positivity
  unfold scalarResolventGap
  have h :
      (x + y + x * y) / (b + ε) + 1 / (b + 3 * ε) -
        x * y / b - (1 + x + y) / (b + 2 * ε) =
        ε * (-6 * ε ^ 2 + 2 * ε * ((1 - x) + (1 - y)) * (b + 3 * ε) -
          (1 - x) * (1 - y) * (b + 2 * ε) * (b + 3 * ε)) /
          (b * (b + ε) * (b + 2 * ε) * (b + 3 * ε)) := by
    field_simp [hb.ne', hb1, hb2, hb3]
    <;> ring
  rw [h, div_div, mul_comm (b * (b + ε) * (b + 2 * ε) * (b + 3 * ε))]

private def expCubicRemainder (x : ℝ) : ℝ :=
  (Real.exp x - (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) / x ^ 3

private theorem expCubicRemainder_tendsto :
    Tendsto expCubicRemainder (𝓝 0) (𝓝 0) := by
  have h := Real.exp_sub_sum_range_succ_isLittleO_pow 3
  have ht := h.tendsto_div_nhds_zero
  have hsum (x : ℝ) :
      (∑ i ∈ Finset.range (3 + 1), x ^ i / (i.factorial : ℝ)) =
        1 + x + x ^ 2 / 2 + x ^ 3 / 6 := by
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] <;> ring
  delta expCubicRemainder
  simpa only [hsum] using ht

private def thirdCoefficient (t ε : ℝ) : ℝ :=
  t ^ 3 / 6 + t ^ 3 * expCubicRemainder (-(ε * t))

private theorem thirdCoefficient_tendsto (t : ℝ) :
    Tendsto (thirdCoefficient t) (𝓝 0) (𝓝 (t ^ 3 / 6)) := by
  have harg : Tendsto (fun ε : ℝ => -(ε * t)) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun ε : ℝ => -(ε * t)) by fun_prop).tendsto 0
  delta thirdCoefficient
  simpa only [Function.comp_def, mul_zero, add_zero] using
    ((expCubicRemainder_tendsto.comp harg).const_mul (t ^ 3)).const_add (t ^ 3 / 6)

private theorem one_sub_exp_eq {t ε : ℝ} (ht : t ≠ 0) (hε : ε ≠ 0) :
    1 - Real.exp (-(ε * t)) =
      ε * (t - ε * t ^ 2 / 2 + ε ^ 2 * thirdCoefficient t ε) := by
  unfold thirdCoefficient expCubicRemainder
  field_simp [ht, hε]
  <;> ring

/-- The exact reciprocal difference for the Laguerre times scaled to center b. -/
def exceptionalScalarGap (b ε : ℝ) : ℝ :=
  scalarResolventGap (Real.exp (-(ε * (firstTime / b))))
    (Real.exp (-(ε * (secondTime / b)))) b ε

private theorem sample_square_sum : firstTime ^ 2 + secondTime ^ 2 = 24 := by
  nlinarith only [congrArg (fun x : ℝ => x ^ 2) sample_sum, sample_product]

private def productCoefficient (u v ε α β : ℝ) : ℝ :=
  u * β + v * α + (u * v) ^ 2 / 4 -
    ε * (u ^ 2 * β + v ^ 2 * α) / 2 + ε ^ 2 * α * β

private theorem unitNumerator_factor (ε α β : ℝ) :
    let u := firstTime
    let v := secondTime
    let U := u - ε * u ^ 2 / 2 + ε ^ 2 * α
    let V := v - ε * v ^ 2 / 2 + ε ^ 2 * β;
    -6 + 2 * (U + V) * (1 + 3 * ε) - U * V * (1 + 2 * ε) * (1 + 3 * ε) =
      ε ^ 2 * (2 * (α + β) * (1 + 3 * ε) - 18 + 108 * ε -
        productCoefficient u v ε α β * (1 + 2 * ε) * (1 + 3 * ε)) := by
  dsimp only
  have hsum :
      (firstTime - ε * firstTime ^ 2 / 2 + ε ^ 2 * α) +
        (secondTime - ε * secondTime ^ 2 / 2 + ε ^ 2 * β) =
        6 - 12 * ε + ε ^ 2 * (α + β) := by
    linear_combination sample_sum - (ε / 2) * sample_square_sum
  have hproduct :
      (firstTime - ε * firstTime ^ 2 / 2 + ε ^ 2 * α) *
        (secondTime - ε * secondTime ^ 2 / 2 + ε ^ 2 * β) =
        6 - 18 * ε + ε ^ 2 * productCoefficient firstTime secondTime ε α β := by
    calc
      _ = firstTime * secondTime -
          ε * (firstTime * secondTime) * (firstTime + secondTime) / 2 +
          ε ^ 2 * productCoefficient firstTime secondTime ε α β := by
        unfold productCoefficient
        ring
      _ = _ := by rw [sample_sum, sample_product]; ring
  rw [hsum, hproduct]
  ring

private def unitGapQuotient (ε α β : ℝ) : ℝ :=
  (2 * (α + β) * (1 + 3 * ε) - 18 + 108 * ε -
    productCoefficient firstTime secondTime ε α β * (1 + 2 * ε) * (1 + 3 * ε)) /
    (residueMass (Real.exp (-(ε * firstTime))) (Real.exp (-(ε * secondTime))) *
      (1 + ε) * (1 + 2 * ε) * (1 + 3 * ε))

private theorem unitGapQuotient_exact {ε : ℝ} (hε : 0 < ε) :
    exceptionalScalarGap 1 ε / ε ^ 5 =
      unitGapQuotient ε (thirdCoefficient firstTime ε) (thirdCoefficient secondTime ε) := by
  have ht := sample_times_ordered.1
  have hs := ht.trans sample_times_ordered.2
  have hu := one_sub_exp_eq ht.ne' hε.ne'
  have hv := one_sub_exp_eq hs.ne' hε.ne'
  unfold exceptionalScalarGap
  simp only [div_one]
  rw [scalarResolventGap_clear _ _ zero_lt_one hε, hu, hv]
  simp only [one_mul]
  have hfactor (U V : ℝ) :
      ε * (-6 * ε ^ 2 + 2 * ε * (ε * U + ε * V) * (1 + 3 * ε) -
        ε * U * (ε * V) * (1 + 2 * ε) * (1 + 3 * ε)) =
      ε ^ 3 * (-6 + 2 * (U + V) * (1 + 3 * ε) -
        U * V * (1 + 2 * ε) * (1 + 3 * ε)) := by ring
  rw [hfactor, unitNumerator_factor ε (thirdCoefficient firstTime ε)
    (thirdCoefficient secondTime ε)]
  unfold unitGapQuotient
  rw [← mul_assoc (ε ^ 3), ← pow_add ε 3 2, div_div, mul_comm _ (ε ^ 5),
    mul_div_mul_left _ _ (pow_ne_zero 5 hε.ne')]
  simp only [mul_assoc]

private theorem unitGapQuotient_tendsto :
    Tendsto (fun ε => unitGapQuotient ε (thirdCoefficient firstTime ε)
      (thirdCoefficient secondTime ε)) (𝓝 0) (𝓝 (-15 / 4)) := by
  have hcontinuous :
      ContinuousAt (fun x : ℝ × (ℝ × ℝ) => unitGapQuotient x.1 x.2.1 x.2.2)
        (0, firstTime ^ 3 / 6, secondTime ^ 3 / 6) := by
    unfold unitGapQuotient
    apply ContinuousAt.div
    · unfold productCoefficient
      fun_prop
    · unfold residueMass
      fun_prop
    · norm_num [residueMass]
  have hargs := (tendsto_id (x := 𝓝 (0 : ℝ))).prodMk_nhds
    ((thirdCoefficient_tendsto firstTime).prodMk_nhds (thirdCoefficient_tendsto secondTime))
  have h := hcontinuous.tendsto.comp hargs
  have hcube : firstTime ^ 3 + secondTime ^ 3 = 108 := by
    calc
      _ = (firstTime + secondTime) ^ 3 -
          3 * (firstTime * secondTime) * (firstTime + secondTime) := by ring
      _ = _ := by rw [sample_sum, sample_product]; norm_num
  have hvalue : unitGapQuotient 0 (firstTime ^ 3 / 6) (secondTime ^ 3 / 6) = -15 / 4 := by
    unfold unitGapQuotient productCoefficient
    simp only [zero_mul, mul_zero, sub_zero, zero_add, add_zero, pow_two, mul_one,
      neg_zero, Real.exp_zero]
    have hcross : firstTime * (secondTime ^ 3 / 6) + secondTime * (firstTime ^ 3 / 6) = 24 := by
      calc
        _ = (firstTime * secondTime) * (firstTime ^ 2 + secondTime ^ 2) / 6 := by ring
        _ = _ := by rw [sample_product, sample_square_sum]; norm_num
    rw [hcross, sample_product]
    norm_num [residueMass]
    linarith only [hcube]
  simpa only [Function.comp_def, id_eq, hvalue] using h

private theorem exceptionalScalarGap_unit_fifth :
    Tendsto (fun ε : ℝ => exceptionalScalarGap 1 ε / ε ^ 5)
      (𝓝[Set.Ioi 0] 0) (𝓝 (-15 / 4)) := by
  refine (unitGapQuotient_tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (unitGapQuotient_exact (Set.mem_Ioi.mp hε)).symm

private theorem exceptionalScalarGap_scale {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    exceptionalScalarGap b ε / ε ^ 5 =
      (exceptionalScalarGap 1 (ε / b) / (ε / b) ^ 5) / b ^ 6 := by
  have hscale (t : ℝ) : ε * (t / b) = ε / b * t := by ring
  unfold exceptionalScalarGap scalarResolventGap
  simp only [div_one, hscale]
  have hrate (j : ℝ) : 1 + j * (ε / b) = (b + j * ε) / b := by
    field_simp [hb.ne'] <;> ring
  rw [show 1 + ε / b = (b + ε) / b by simpa using hrate 1, hrate 2, hrate 3]
  simp only [div_div_eq_mul_div, div_pow, one_div]
  have h₁ : b + ε ≠ 0 := by positivity
  have h₂ : b + 2 * ε ≠ 0 := by positivity
  have h₃ : b + 3 * ε ≠ 0 := by positivity
  have hmass : residueMass (Real.exp (-(ε / b * firstTime)))
      (Real.exp (-(ε / b * secondTime))) ≠ 0 :=
    (residueMass_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  field_simp [hb.ne', hε.ne', h₁, h₂, h₃, hmass] <;> ring

/-- At a positive shifted center b the four adjacent rates give exactly
fifth order. The limiting coefficient is nonzero. -/
theorem exceptionalScalarGap_fifth {b : ℝ} (hb : 0 < b) :
    Tendsto (fun ε : ℝ => exceptionalScalarGap b ε / ε ^ 5)
      (𝓝[Set.Ioi 0] 0) (𝓝 (-15 / (4 * b ^ 6))) := by
  have hscale : Tendsto (fun ε : ℝ => ε / b) (𝓝[Set.Ioi 0] 0)
      (𝓝[Set.Ioi 0] 0) := by
    have hcont : ContinuousWithinAt (fun ε : ℝ => ε / b) (Set.Ioi 0) 0 :=
      (show Continuous (fun ε : ℝ => ε / b) by fun_prop).continuousWithinAt
    simpa only [zero_div] using hcont.tendsto_nhdsWithin
      (fun ε hε => Set.mem_Ioi.mpr (div_pos (Set.mem_Ioi.mp hε) hb))
  have hvalue : ((-15 : ℝ) / 4) / b ^ 6 = -15 / (4 * b ^ 6) := div_div _ _ _
  have h := (exceptionalScalarGap_unit_fifth.comp hscale).div_const (b ^ 6)
  rw [hvalue] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact (exceptionalScalarGap_scale hb (Set.mem_Ioi.mp hε)).symm

section PhysicalTriangle

open Matrix NormedSpace

abbrev TriangleMatrix := Matrix (Fin 3) (Fin 3) ℝ

private def stationaryCoordinate : ℝ := Real.sqrt (1 / 3)
private def portCoordinate : ℝ := Real.sqrt (2 / 3)
private def hiddenCoordinate : ℝ := Real.sqrt (1 / 2)

private def baseFrame : TriangleMatrix :=
  !![stationaryCoordinate, portCoordinate, 0;
     stationaryCoordinate, -portCoordinate / 2, hiddenCoordinate;
     stationaryCoordinate, -portCoordinate / 2, -hiddenCoordinate]

private theorem baseFrame_mul_transpose : baseFrame * baseFrameᵀ = 1 := by
  have h₀ : stationaryCoordinate ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have h₁ : portCoordinate ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have h₂ : hiddenCoordinate ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [baseFrame, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply] <;> nlinarith only [h₀, h₁, h₂]

private def rotation (p : ℝ) : TriangleMatrix :=
  !![1, 0, 0; 0, Real.sqrt p, Real.sqrt (1 - p); 0, Real.sqrt (1 - p), -Real.sqrt p]

private theorem rotation_mul_transpose {p : ℝ} (hp : p ∈ Icc 0 1) :
    rotation p * (rotation p)ᵀ = 1 := by
  have h₁ := Real.sq_sqrt hp.1
  have h₂ := Real.sq_sqrt (sub_nonneg.mpr hp.2)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [rotation, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      Matrix.one_apply] <;> nlinarith only [h₁, h₂]

private def modeFrame (p : ℝ) : TriangleMatrix := baseFrame * rotation p

private theorem modeFrame_mul_transpose {p : ℝ} (hp : p ∈ Icc 0 1) :
    modeFrame p * (modeFrame p)ᵀ = 1 := by
  simp only [modeFrame, Matrix.transpose_mul]
  calc
    _ = baseFrame * (rotation p * (rotation p)ᵀ) * baseFrameᵀ := by
      simp only [Matrix.mul_assoc]
    _ = 1 := by rw [rotation_mul_transpose hp, mul_one, baseFrame_mul_transpose]

private theorem modeFrame_transpose_mul {p : ℝ} (hp : p ∈ Icc 0 1) :
    (modeFrame p)ᵀ * modeFrame p = 1 :=
  mul_eq_one_comm.mp (modeFrame_mul_transpose hp)

private theorem modeFrame_first_column (p : ℝ) (i : Fin 3) :
    modeFrame p i 0 = stationaryCoordinate := by
  fin_cases i <;>
    norm_num [modeFrame, baseFrame, rotation, Matrix.mul_apply, Fin.sum_univ_three]

private def modeMatrix (p : ℝ) (r : Fin 3 → ℝ) : TriangleMatrix :=
  modeFrame p * Matrix.diagonal r * (modeFrame p)ᵀ

private theorem modeMatrix_entry (p : ℝ) (r : Fin 3 → ℝ) (i j : Fin 3) :
    modeMatrix p r i j =
      modeFrame p i 0 * r 0 * modeFrame p j 0 +
      modeFrame p i 1 * r 1 * modeFrame p j 1 +
      modeFrame p i 2 * r 2 * modeFrame p j 2 := by
  rw [modeMatrix, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.transpose_apply, Fin.sum_univ_three]
  <;> ring

private theorem modeMatrix_port {p : ℝ} (hp : p ∈ Icc 0 1) (r : Fin 3 → ℝ) :
    modeMatrix p r 0 0 = r 0 / 3 + 2 / 3 * (p * r 1 + (1 - p) * r 2) := by
  have h₀ : stationaryCoordinate ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have h₁ : portCoordinate ^ 2 = 2 / 3 := Real.sq_sqrt (by norm_num)
  have h₂ := Real.sq_sqrt hp.1
  have h₃ := Real.sq_sqrt (sub_nonneg.mpr hp.2)
  rw [modeMatrix_entry]
  simp [modeFrame, baseFrame, rotation, Matrix.mul_apply, Fin.sum_univ_three]
  calc
    _ = stationaryCoordinate ^ 2 * r 0 +
      portCoordinate ^ 2 * ((Real.sqrt p) ^ 2 * r 1 + (Real.sqrt (1 - p)) ^ 2 * r 2) := by
      ring
    _ = _ := by rw [h₀, h₁, h₂, h₃]; ring

private theorem modeMatrix_mul {p : ℝ} (hp : p ∈ Icc 0 1) (r s : Fin 3 → ℝ) :
    modeMatrix p r * modeMatrix p s = modeMatrix p (fun i => r i * s i) := by
  unfold modeMatrix
  calc
    _ = modeFrame p *
        (Matrix.diagonal r * ((modeFrame p)ᵀ * modeFrame p) * Matrix.diagonal s) *
        (modeFrame p)ᵀ := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [modeFrame_transpose_mul hp, mul_one, Matrix.diagonal_mul_diagonal]

private theorem modeMatrix_add (p : ℝ) (r s : Fin 3 → ℝ) :
    modeMatrix p r + modeMatrix p s = modeMatrix p (r + s) := by
  change modeMatrix p r + modeMatrix p s = modeMatrix p (fun i => r i + s i)
  simp only [modeMatrix, ← Matrix.diagonal_add r s, Matrix.mul_add, Matrix.add_mul]

private theorem modeMatrix_const_one {p : ℝ} (hp : p ∈ Icc 0 1) :
    modeMatrix p 1 = 1 := by
  rw [modeMatrix, Matrix.diagonal_one', mul_one, modeFrame_mul_transpose hp]

private theorem modeMatrix_smul (p t : ℝ) (r : Fin 3 → ℝ) :
    t • modeMatrix p r = modeMatrix p (t • r) := by
  simp only [modeMatrix, Matrix.diagonal_smul, Matrix.mul_smul, Matrix.smul_mul]

private theorem modeMatrix_exp {p : ℝ} (hp : p ∈ Icc 0 1) (r : Fin 3 → ℝ) :
    exp (modeMatrix p r) = modeMatrix p (fun i => Real.exp (r i)) := by
  have hframe := modeFrame_mul_transpose hp
  have hunit : IsUnit (modeFrame p)ᵀ :=
    (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_left_inverse hframe)
  simp only [modeMatrix]
  rw [show exp (modeFrame p * Matrix.diagonal r * (modeFrame p)ᵀ) =
      modeFrame p * exp (Matrix.diagonal r) * (modeFrame p)ᵀ by
    simpa only [Matrix.inv_eq_left_inv hframe] using Matrix.exp_conj' _ _ hunit]
  simp only [Matrix.exp_diagonal, Pi.exp_def, ← Real.exp_eq_exp_ℝ]

private def minusShare (x y : ℝ) : ℝ := x * y / residueMass x y

private def oddShare (x y : ℝ) : ℝ := (x + y + x * y) / residueMass x y

private theorem shares {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    1 - oddShare x y = 1 / residueMass x y ∧
    1 - minusShare x y = (1 + x + y) / residueMass x y := by
  constructor <;> simp only [oddShare, minusShare] <;>
    field_simp [(residueMass_pos hx hy).ne'] <;> unfold residueMass <;> ring

private theorem shares_mem {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    oddShare x y ∈ Icc 0 1 ∧ minusShare x y ∈ Icc 0 1 := by
  have hm := residueMass_pos hx hy
  obtain ⟨hodd, heven⟩ := shares hx hy
  refine ⟨⟨by unfold oddShare; positivity, sub_nonneg.mp ?_⟩,
    ⟨by unfold minusShare; positivity, sub_nonneg.mp ?_⟩⟩
  · rw [hodd]
    positivity
  · rw [heven]
    positivity

/-- Unit-mass stiffness and normalized generator for the prescribed two-mode
law. The stationary mode is the constant vector. -/
def triangleStiffness (p rate₁ μ : ℝ) : TriangleMatrix :=
  modeMatrix p ![0, rate₁, μ]

/-- Temperature at the sole labelled port, vertex 0, from a unit heat impulse. -/
def trianglePortHeat (p rate₁ μ t : ℝ) : ℝ :=
  exp ((-t) • triangleStiffness p rate₁ μ) 0 0

/-- Centered inverse in the orthonormal frame, with the stationary mode removed. -/
def triangleCenteredInverse (p rate₁ μ z : ℝ) : TriangleMatrix :=
  modeMatrix p ![0, (rate₁ + z)⁻¹, (μ + z)⁻¹]

/-- The fixed projection onto the two positive modes at unit masses. -/
def triangleCenteredProjection : TriangleMatrix :=
  1 - (1 / 3 : ℝ) • Matrix.of (fun _ _ : Fin 3 => (1 : ℝ))

private theorem triangle_projection_frame {p : ℝ} (hp : p ∈ Icc 0 1) :
    modeMatrix p ![0, 1, 1] = triangleCenteredProjection := by
  have h₀ : stationaryCoordinate ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  ext i j
  have h := congrArg (fun M : TriangleMatrix => M i j) (modeMatrix_const_one hp)
  change modeMatrix p 1 i j = (1 : TriangleMatrix) i j at h
  rw [modeMatrix_entry] at h
  simp only [Pi.one_apply, mul_one, modeFrame_first_column] at h
  rw [modeMatrix_entry]
  simp [triangleCenteredProjection, modeFrame_first_column]
  linear_combination h - h₀

theorem triangle_centered_inverse {p rate₁ μ z : ℝ} (hp : p ∈ Icc 0 1)
    (hrate₁ : rate₁ + z ≠ 0) (hμ : μ + z ≠ 0) :
    (triangleStiffness p rate₁ μ + z • (1 : TriangleMatrix)) *
      triangleCenteredInverse p rate₁ μ z = triangleCenteredProjection := by
  rw [triangleStiffness, triangleCenteredInverse, ← modeMatrix_const_one hp,
    modeMatrix_smul, modeMatrix_add, modeMatrix_mul hp, ← triangle_projection_frame hp]
  congr 1
  funext i
  fin_cases i <;> norm_num [hrate₁, hμ]

theorem triangle_inverse_is_centered {p rate₁ μ z : ℝ} (hp : p ∈ Icc 0 1) :
    triangleCenteredProjection * triangleCenteredInverse p rate₁ μ z =
      triangleCenteredInverse p rate₁ μ z := by
  rw [triangleCenteredInverse, ← triangle_projection_frame hp, modeMatrix_mul hp]
  congr 1
  funext i
  fin_cases i <;> norm_num

private theorem modeFrame_entry_abs_le_one {p : ℝ} (hp : p ∈ Icc 0 1) (i j : Fin 3) :
    |modeFrame p i j| ≤ 1 := by
  have h := congrArg (fun M : TriangleMatrix => M i i) (modeFrame_mul_transpose hp)
  change (modeFrame p * (modeFrame p)ᵀ) i i = (1 : TriangleMatrix) i i at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h
  apply abs_le_one_iff_mul_self_le_one.mpr
  rw [← h]
  exact Finset.single_le_sum (fun k _ => mul_self_nonneg (modeFrame p i k)) (Finset.mem_univ j)

/-- Symmetry, the zero row sums, and strictly negative off-diagonal
entries certify a complete positive-conductance network on three fixed
unit masses. The off-diagonal conductance is the negative stiffness entry. -/
theorem triangle_stiffness_physical {p a ε u v : ℝ}
    (hp : p ∈ Icc 0 1) (hε : 0 < ε) (hbox : 18 * ε < a)
    (hu : u ∈ Icc 0 3) (hv : v ∈ Icc 0 3) :
    let K := triangleStiffness p (a + u * ε) (a + v * ε)
    K.IsSymm ∧ (∀ i, ∑ j, K i j = 0) ∧ ∀ i j, i ≠ j → K i j < 0 := by
  dsimp only
  let r : Fin 3 → ℝ := ![0, a + u * ε, a + v * ε]
  change (modeMatrix p r).IsSymm ∧ (∀ i, ∑ j, modeMatrix p r i j = 0) ∧ _
  refine ⟨Matrix.IsSymm.ext ?_, ?_, ?_⟩
  · intro i j
    simp only [modeMatrix_entry]
    ring
  · intro i
    have hmul : modeMatrix p r * modeFrame p = modeFrame p * Matrix.diagonal r := by
      rw [modeMatrix, Matrix.mul_assoc, Matrix.mul_assoc,
        modeFrame_transpose_mul hp, mul_one]
    have h := congrArg (fun M : TriangleMatrix => M i 0) hmul
    change (modeMatrix p r * modeFrame p) i 0 =
      (modeFrame p * Matrix.diagonal r) i 0 at h
    rw [Matrix.mul_apply, Matrix.mul_diagonal, show r 0 = 0 from rfl, mul_zero] at h
    simp only [modeFrame_first_column, ← Finset.sum_mul] at h
    exact (mul_eq_zero.mp h).resolve_right
      (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 1 / 3)).ne'
  · intro i j hij
    have h := congrArg (fun M : TriangleMatrix => M i j) (modeFrame_mul_transpose hp)
    change (modeFrame p * (modeFrame p)ᵀ) i j = (1 : TriangleMatrix) i j at h
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hij,
      Fin.sum_univ_three, modeFrame_first_column] at h
    have h₀ : stationaryCoordinate ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
    have hsum : modeFrame p i 1 * modeFrame p j 1 + modeFrame p i 2 * modeFrame p j 2 =
        -(1 / 3 : ℝ) := by linear_combination h - h₀
    have bound (k : Fin 3) : modeFrame p i k * modeFrame p j k ≤ 1 := by
      calc
        _ ≤ |modeFrame p i k * modeFrame p j k| := le_abs_self _
        _ ≤ 1 := by
          rw [abs_mul]
          simpa using mul_le_mul (modeFrame_entry_abs_le_one hp i k)
            (modeFrame_entry_abs_le_one hp j k) (abs_nonneg _) (zero_le_one : (0 : ℝ) ≤ 1)
    change modeMatrix p r i j < 0
    rw [modeMatrix_entry]
    simp only [show r 0 = 0 from rfl, show r 1 = a + u * ε from rfl,
      show r 2 = a + v * ε from rfl, mul_zero, zero_mul, zero_add]
    calc
      _ = -(a / 3) + (u * ε) * (modeFrame p i 1 * modeFrame p j 1) +
          (v * ε) * (modeFrame p i 2 * modeFrame p j 2) := by
        linear_combination a * hsum
      _ ≤ -(a / 3) + (u * ε) * 1 + (v * ε) * 1 := by
        exact add_le_add
          (add_le_add_right (mul_le_mul_of_nonneg_left (bound 1) (mul_nonneg hu.1 hε.le)) (-(a / 3)))
          (mul_le_mul_of_nonneg_left (bound 2) (mul_nonneg hv.1 hε.le))
      _ < 0 := by
        nlinarith only [hbox, mul_le_mul_of_nonneg_right hu.2 hε.le,
          mul_le_mul_of_nonneg_right hv.2 hε.le]

private theorem trianglePortHeat_modes {p : ℝ} (hp : p ∈ Icc 0 1) (rate₁ μ t : ℝ) :
    trianglePortHeat p rate₁ μ t =
      1 / 3 + 2 / 3 * (p * Real.exp (-(rate₁ * t)) + (1 - p) * Real.exp (-(μ * t))) := by
  rw [trianglePortHeat, triangleStiffness, modeMatrix_smul, modeMatrix_exp hp, modeMatrix_port hp]
  change Real.exp (-t * 0) / 3 + 2 / 3 *
      (p * Real.exp (-t * rate₁) + (1 - p) * Real.exp (-t * μ)) = _
  rw [mul_zero, Real.exp_zero, show -t * rate₁ = -(rate₁ * t) by ring,
    show -t * μ = -(μ * t) by ring]

private theorem triangle_heat_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a ε t : ℝ) :
    trianglePortHeat (oddShare x y) (a + ε) (a + 3 * ε) t -
      trianglePortHeat (minusShare x y) a (a + 2 * ε) t =
      2 / 3 * scalarHeatGap x y a ε t := by
  have hp := shares_mem hx hy
  have hs := shares hx hy
  have hmode (j : ℕ) :
      Real.exp (-((a + (j : ℝ) * ε) * t)) =
        Real.exp (-(a * t)) * Real.exp (-(ε * t)) ^ j := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    ring
  have h₁ := hmode 1
  have h₂ := hmode 2
  have h₃ := hmode 3
  norm_num at h₁ h₂ h₃
  rw [trianglePortHeat_modes hp.1, trianglePortHeat_modes hp.2, h₁, h₂, h₃, hs.1, hs.2]
  unfold oddShare minusShare scalarHeatGap
  ring

private theorem triangle_resolvent_gap {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (a z ε : ℝ) :
    triangleCenteredInverse (oddShare x y) (a + ε) (a + 3 * ε) z 0 0 -
      triangleCenteredInverse (minusShare x y) a (a + 2 * ε) z 0 0 =
      2 / 3 * scalarResolventGap x y (a + z) ε := by
  have hp := shares_mem hx hy
  have hs := shares hx hy
  unfold triangleCenteredInverse
  rw [modeMatrix_port hp.1, modeMatrix_port hp.2, hs.1, hs.2]
  change 0 / 3 + 2 / 3 * (oddShare x y * (a + ε + z)⁻¹ +
      1 / residueMass x y * (a + 3 * ε + z)⁻¹) -
    (0 / 3 + 2 / 3 * (minusShare x y * (a + z)⁻¹ +
      (1 + x + y) / residueMass x y * (a + 2 * ε + z)⁻¹)) = _
  rw [show a + ε + z = a + z + ε by ring, show a + 3 * ε + z = a + z + 3 * ε by ring,
    show a + 2 * ε + z = a + z + 2 * ε by ring]
  unfold oddShare minusShare scalarResolventGap
  ring

private def firstRoot (b ε : ℝ) : ℝ := Real.exp (-(ε * (firstTime / b)))
private def secondRoot (b ε : ℝ) : ℝ := Real.exp (-(ε * (secondTime / b)))

/-- The first atom's probability in each of the two laws. -/
def exceptionalShare (plus : Bool) (b ε : ℝ) : ℝ :=
  if plus then oddShare (firstRoot b ε) (secondRoot b ε)
  else minusShare (firstRoot b ε) (secondRoot b ε)

private theorem exceptionalShare_mem (plus : Bool) (b ε : ℝ) :
    exceptionalShare plus b ε ∈ Icc 0 1 := by
  have h := shares_mem (Real.exp_pos (-(ε * (firstTime / b))))
    (Real.exp_pos (-(ε * (secondTime / b))))
  cases plus
  · exact h.2
  · exact h.1

/-- The two adjacent-rate realizations on the same complete triangle. -/
def exceptionalStiffness (plus : Bool) (a b ε : ℝ) : TriangleMatrix :=
  triangleStiffness (exceptionalShare plus b ε)
    (if plus then a + ε else a) (if plus then a + 3 * ε else a + 2 * ε)

def exceptionalHeat (plus : Bool) (a b ε t : ℝ) : ℝ :=
  exp ((-t) • exceptionalStiffness plus a b ε) 0 0

def exceptionalCenteredInverse (plus : Bool) (a b z ε : ℝ) : TriangleMatrix :=
  triangleCenteredInverse (exceptionalShare plus b ε)
    (if plus then a + ε else a) (if plus then a + 3 * ε else a + 2 * ε) z

theorem exceptional_network_physical (plus : Bool) {a ε : ℝ} (b : ℝ)
    (hε : 0 < ε) (hbox : 18 * ε < a) :
    let K := exceptionalStiffness plus a b ε
    K.IsSymm ∧ (∀ i, ∑ j, K i j = 0) ∧ ∀ i j, i ≠ j → K i j < 0 := by
  have hp := exceptionalShare_mem plus b ε
  cases plus
  · simpa [exceptionalStiffness] using
      (triangle_stiffness_physical (u := 0) (v := 2) hp hε hbox
        (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]))
  · simpa [exceptionalStiffness] using
      (triangle_stiffness_physical (u := 1) (v := 3) hp hε hbox
        (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc]))

theorem exceptional_inverse_identity (plus : Bool) {a z ε : ℝ} (b : ℝ)
    (ha : 0 < a) (hz : 0 ≤ z) (hε : 0 < ε) :
    (exceptionalStiffness plus a b ε + z • (1 : TriangleMatrix)) *
      exceptionalCenteredInverse plus a b z ε = triangleCenteredProjection := by
  have hp := exceptionalShare_mem plus b ε
  cases plus
  · simpa [exceptionalStiffness, exceptionalCenteredInverse] using
      triangle_centered_inverse hp (show a + z ≠ 0 by positivity)
        (show a + 2 * ε + z ≠ 0 by positivity)
  · simpa [exceptionalStiffness, exceptionalCenteredInverse] using
      triangle_centered_inverse hp (show a + ε + z ≠ 0 by positivity)
        (show a + 3 * ε + z ≠ 0 by positivity)

theorem exceptional_heat_samples (a b ε t : ℝ)
    (ht : t = 0 ∨ t = firstTime / b ∨ t = secondTime / b) :
    exceptionalHeat true a b ε t = exceptionalHeat false a b ε t := by
  apply sub_eq_zero.mp
  change trianglePortHeat (oddShare (firstRoot b ε) (secondRoot b ε)) (a + ε) (a + 3 * ε) t -
    trianglePortHeat (minusShare (firstRoot b ε) (secondRoot b ε)) a (a + 2 * ε) t = 0
  have hx : 0 < firstRoot b ε := Real.exp_pos _
  have hy : 0 < secondRoot b ε := Real.exp_pos _
  rw [triangle_heat_gap hx hy]
  rcases ht with rfl | rfl | rfl <;>
    simp [scalarHeatGap, firstRoot, secondRoot]

/-- The fifth-order coefficient of the physical port readout with the
two mass-normalized hidden modes and the stationary pole removed. -/
theorem exceptional_physical_gap_fifth {a z : ℝ} (hb : 0 < a + z) :
    Tendsto (fun ε : ℝ =>
      (exceptionalCenteredInverse true a (a + z) z ε 0 0 -
        exceptionalCenteredInverse false a (a + z) z ε 0 0) / ε ^ 5)
      (𝓝[Set.Ioi 0] 0) (𝓝 (-5 / (2 * (a + z) ^ 6))) := by
  have h := (exceptionalScalarGap_fifth hb).const_mul (2 / 3)
  have hvalue : (2 / 3 : ℝ) * (-15 / (4 * (a + z) ^ 6)) =
      -5 / (2 * (a + z) ^ 6) := by
    field_simp [hb.ne'] <;> ring
  rw [hvalue] at h
  refine h.congr' (Eventually.of_forall fun ε => ?_)
  have hx : 0 < firstRoot (a + z) ε := Real.exp_pos _
  have hy : 0 < secondRoot (a + z) ε := Real.exp_pos _
  change 2 / 3 * (exceptionalScalarGap (a + z) ε / ε ^ 5) =
    (triangleCenteredInverse (oddShare (firstRoot (a + z) ε) (secondRoot (a + z) ε))
        (a + ε) (a + 3 * ε) z 0 0 -
      triangleCenteredInverse (minusShare (firstRoot (a + z) ε) (secondRoot (a + z) ε))
        a (a + 2 * ε) z 0 0) / ε ^ 5
  rw [triangle_resolvent_gap hx hy]
  change 2 / 3 * (exceptionalScalarGap (a + z) ε / ε ^ 5) =
    (2 / 3 * exceptionalScalarGap (a + z) ε) / ε ^ 5
  exact (mul_div_assoc _ _ _).symm

end PhysicalTriangle

end PortExceptionalCenterOrder
