/- GID: D5/S3/Analytic/ChammamHermiteIndex/MomentOperators
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Gaussian Hermite moments and the formal rank-one resolvent. -/

import D5.S3.Analytic.ChammamCauchyPositivity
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

/-! ## Hermite moments and polynomial norms -/

namespace Hermite

open Polynomial
open scoped Nat

noncomputable section

private abbrev Poly := Polynomial ℝ

/-- The normalized Gaussian moments of variance (1/2). -/
private def moment : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => (n + 1 : ℕ) * moment n / 2

private theorem moment_even (n : ℕ) : moment (2 * n) = ((2 * n - 1)‼ : ℝ) / 2 ^ n := by
  induction n with
  | zero => norm_num [moment, Nat.doubleFactorial]
  | succ n ih =>
      rw [show 2 * (n + 1) = 2 * n + 2 by omega, moment, ih,
        show 2 * n + 2 - 1 = 2 * n + 1 by omega, Nat.doubleFactorial_add_one]
      push_cast
      rw [pow_succ]
      ring

private theorem moment_odd (n : ℕ) : moment (2 * n + 1) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, moment, ih]
      simp

/-- Extend the moments linearly along the monomial basis. -/
private def H : Poly →ₗ[ℝ] ℝ := (basisMonomials ℝ).constr ℝ moment

@[simp] private theorem H_X_pow (n : ℕ) : H (X ^ n) = moment n := by
  simpa [H, monomial_one_right_eq_X_pow] using (basisMonomials ℝ).constr_basis ℝ moment n

@[simp] private theorem H_one : H 1 = 1 := by
  simpa only [pow_zero, moment] using H_X_pow 0

private theorem H_C_mul (a : ℝ) (p : Poly) : H (C a * p) = a * H p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- Algebraic integration by parts, extended from monomials by linearity. -/
private theorem H_X_mul (p : Poly) : H (X * p) = H (derivative p) / 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [mul_add, derivative_add, map_add, map_add, hp, hq]
      ring
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', derivative_C_mul,
        H_C_mul, H_C_mul]
      cases n with
      | zero =>
          have hx : H X = 0 := by simpa only [pow_one, moment] using H_X_pow 1
          simp [hx]
      | succ n =>
          rw [derivative_X_pow_succ, H_C_mul, H_X_pow, H_X_pow, moment]
          push_cast
          ring

private theorem derivative_hermite_succ (n : ℕ) :
    derivative (hermite (n + 1)) = C (n + 1 : ℤ) * hermite n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [hermite_succ (n + 1), derivative_sub, derivative_mul, derivative_X, one_mul, ih,
        derivative_C_mul]
      rw [← mul_left_comm (C (n + 1 : ℤ)) X, add_sub_assoc, ← mul_sub, ← hermite_succ n]
      simp only [Nat.cast_succ, map_add, map_one, add_mul, one_mul]
      ring

local notation "s" => Real.sqrt 2

/-- The probabilists' Hermite polynomial evaluated at `sqrt 2 * X`. -/
private def h (n : ℕ) : Poly := ((hermite n).map (Int.castRingHom ℝ)).comp (C s * X)

@[simp] private theorem h_zero : h 0 = 1 := by
  simp [h]

private theorem sqrt_two_mul_self : s * s = 2 := by
  nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem derivative_h_succ (n : ℕ) :
    derivative (h (n + 1)) = C (s * (n + 1)) * h n := by
  rw [h, derivative_comp, derivative_C_mul_X, derivative_map]
  simp only [h,
    derivative_hermite_succ, Polynomial.map_mul, map_C, Int.coe_castRingHom, Int.cast_add,
    Int.cast_natCast, Int.cast_one, mul_comp, C_comp, ← mul_assoc, ← map_mul]

private theorem h_succ (n : ℕ) :
    h (n + 1) = C s * X * h n - C (s / 2) * derivative (h n) := by
  have hscale : (s / 2) * s = 1 := by nlinarith [sqrt_two_mul_self]
  simp only [h, hermite_succ, Polynomial.map_sub, Polynomial.map_mul, map_X, sub_comp,
    mul_comp, X_comp, derivative_comp, derivative_C_mul_X, derivative_map,
    ← mul_assoc, ← map_mul, hscale, map_one, one_mul]

/-- The raising operation on the first factor is adjoint to scaled differentiation. -/
private theorem H_h_succ_mul (n : ℕ) (q : Poly) :
    H (h (n + 1) * q) = (s / 2) * H (h n * derivative q) := by
  rw [h_succ, sub_mul, map_sub]
  simp only [mul_assoc, H_C_mul]
  rw [H_X_mul, derivative_mul, map_add]
  ring

private theorem H_h_succ_succ (n m : ℕ) :
    H (h (n + 1) * h (m + 1)) = (m + 1) * H (h n * h m) := by
  rw [H_h_succ_mul, derivative_h_succ, mul_left_comm (h n), H_C_mul]
  calc
    _ = (s * s / 2) * (↑m + 1) * H (h n * h m) := by ring
    _ = _ := by rw [sqrt_two_mul_self]; ring

private theorem H_h_sq (n : ℕ) : H (h n ^ 2) = (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_two, H_h_succ_succ, ← pow_two, ih, Nat.factorial_succ]
      push_cast
      rfl

end

end Hermite

/-! ## Gaussian representation of the Hermite moments -/

namespace Gaussian

open Hermite (H Poly moment moment_even moment_odd)
open MeasureTheory Polynomial Set

noncomputable section

/-- Expectation under the Gaussian with mean zero and variance `1 / 2`. -/
private def gaussianExpectation (f : ℝ → ℝ) : ℝ :=
  (∫ x, f x * Real.exp (-(x ^ 2))) / Real.sqrt Real.pi

private theorem integrable_pow_mul_gaussian (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (-(x ^ 2))) := by
  have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  simpa only [Real.rpow_natCast, neg_one_mul] using
    integrable_rpow_mul_exp_neg_mul_sq (b := 1) one_pos hn

private theorem integrable_eval_mul_gaussian (p : Poly) :
    Integrable (fun x : ℝ => p.eval x * Real.exp (-(x ^ 2))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      refine (hp.add hq).congr (ae_of_all _ fun x => ?_)
      simp only [Pi.add_apply, eval_add, add_mul]
  | monomial n a =>
      simpa only [eval_monomial, mul_assoc] using
        (integrable_pow_mul_gaussian n).const_mul a

private theorem integral_pow_mul_gaussian (n : ℕ) :
    (∫ x : ℝ, x ^ n * Real.exp (-(x ^ 2))) =
      (1 + (-1 : ℝ) ^ n) * ((1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2)) := by
  let f : ℝ → ℝ := fun x => x ^ n * Real.exp (-(x ^ 2))
  have hpos : (∫ x in Ioi (0 : ℝ), f x) = (1 / 2) * Real.Gamma (((n : ℝ) + 1) / 2) := by
    have hn : (-1 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    simpa only [f, Real.rpow_natCast, Real.rpow_two] using
      integral_rpow_mul_exp_neg_rpow (p := 2) (by norm_num) hn
  have hreflect : (∫ x in Iic (0 : ℝ), f x) =
      (-1 : ℝ) ^ n * (∫ x in Ioi (0 : ℝ), f x) := by
    calc
      _ = ∫ x in Ioi (0 : ℝ), f (-x) := by
        simpa only [neg_zero] using (integral_comp_neg_Ioi 0 f).symm
      _ = _ := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioi fun x _ => ?_
        have hpow : (-x) ^ n = (-1 : ℝ) ^ n * x ^ n := by
          rw [← mul_pow, neg_one_mul]
        dsimp only [f]
        rw [neg_sq, hpow, mul_assoc]
  change (∫ x, f x) = _
  rw [← integral_add_compl measurableSet_Ioi (integrable_pow_mul_gaussian n),
    compl_Ioi, hreflect, ← one_add_mul, hpos]

private theorem gaussianExpectation_pow (n : ℕ) :
    gaussianExpectation (fun x : ℝ => x ^ n) = moment n := by
  rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hn : n = 2 * k := by omega
    rw [hn, gaussianExpectation, integral_pow_mul_gaussian, moment_even]
    rw [show (-1 : ℝ) ^ (2 * k) = 1 by rw [pow_mul]; norm_num]
    rw [show (((2 * k : ℕ) : ℝ) + 1) / 2 = (k : ℝ) + 1 / 2 by push_cast; ring]
    rw [Real.Gamma_nat_add_half]
    have hπ : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
    field_simp [hπ]
    norm_num
  · have hn : n = 2 * k + 1 := by omega
    rw [hn, gaussianExpectation, integral_pow_mul_gaussian, moment_odd]
    rw [show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_succ, pow_mul]; norm_num]
    simp

/-- The algebraic Hermite moment functional agrees with normalized Gaussian expectation. -/
private theorem H_eq_gaussianExpectation (p : Poly) : H p = gaussianExpectation (fun x => p.eval x) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      simp only [map_add, hp, hq, gaussianExpectation, eval_add, add_mul]
      rw [integral_add (integrable_eval_mul_gaussian p) (integrable_eval_mul_gaussian q), add_div]
  | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, smul_eq_mul,
        Hermite.H_X_pow, ← gaussianExpectation_pow, smul_eq_C_mul]
      simp only [gaussianExpectation, eval_mul, eval_C, eval_pow, eval_X, mul_assoc,
        integral_const_mul, mul_div_assoc]

/-- Domination by a rescaled Cauchy kernel gives a bound for every positive scale. -/
private theorem gaussianExpectation_rational_le (y : ℝ) (hy : 0 < y) :
    gaussianExpectation (fun x => y ^ 2 / (x ^ 2 + y ^ 2)) ≤ 4 * y := by
  let r : ℝ → ℝ := fun x => y ^ 2 / (x ^ 2 + y ^ 2)
  have hdenom (x : ℝ) : 0 < x ^ 2 + y ^ 2 := by positivity
  have hr (x : ℝ) : 0 ≤ r x := div_nonneg (sq_nonneg y) (hdenom x).le
  have hr_eq : r = fun x => (1 + (y⁻¹ * x) ^ 2)⁻¹ := by
    funext x
    dsimp only [r]
    field_simp [hy.ne', (hdenom x).ne']
    ring
  have hr_integrable : Integrable r := by
    rw [hr_eq]
    exact integrable_inv_one_add_mul_sq (inv_ne_zero hy.ne')
  have hr_integral : (∫ x, r x) = Real.pi * y := by
    rw [hr_eq, integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr hy), div_inv_eq_mul]
  have hle (x : ℝ) : r x * Real.exp (-(x ^ 2)) ≤ r x := by
    exact mul_le_of_le_one_right (hr x) (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x)))
  have hcontinuous : Continuous r := by
    exact continuous_const.div (by fun_prop) (fun x => (hdenom x).ne')
  have h_integrable : Integrable (fun x => r x * Real.exp (-(x ^ 2))) := by
    refine hr_integrable.mono' ((hcontinuous.mul (by fun_prop)).aestronglyMeasurable) ?_
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (mul_nonneg (hr x) (Real.exp_pos _).le)]
      exact hle x
  have hπ := Real.sqrt_pos.2 Real.pi_pos
  have hroot : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  calc
    gaussianExpectation r ≤ (∫ x, r x) / Real.sqrt Real.pi :=
      div_le_div_of_nonneg_right (integral_mono h_integrable hr_integrable hle) hπ.le
    _ = Real.sqrt Real.pi * y := by
      rw [hr_integral, div_eq_iff hπ.ne']
      linear_combination y * (Real.sq_sqrt Real.pi_pos.le).symm
    _ ≤ 4 * y := mul_le_mul_of_nonneg_right (hroot.trans (by norm_num)) hy.le

end

end Gaussian

/-! ## Rank-one updates and symmetric DAD moments -/

namespace RankOne

noncomputable section

open Polynomial (X aeval)
open scoped BigOperators

set_option maxHeartbeats 100000

private abbrev Poly := Polynomial ℝ
private abbrev End := Module.End ℝ Poly

-- The normalized functional and positivity predicate from ChammamCauchyPositivity.
private abbrev Functional := { w : Poly →ₗ[ℝ] ℝ // w 1 = 1 }

private def Positive (w : Functional) : Prop := ∀ p : Poly, 0 ≤ w.val (p ^ 2)

private def Symmetric (w : Poly →ₗ[ℝ] ℝ) (T : End) : Prop :=
  ∀ p q : Poly, w (T p * q) = w (p * T q)

private def A : End := LinearMap.mulLeft ℝ X

private def P (w : Functional) : End := w.val.smulRight 1

private def D (w : Functional) (lam : ℝ) : End := 1 + (Real.sqrt lam - 1) • P w

private def dad (w : Functional) (lam : ℝ) : End := D w lam * A * D w lam

private theorem symmetric_A (w : Poly →ₗ[ℝ] ℝ) : Symmetric w A := by
  intro p q
  change w ((X * p) * q) = w (p * (X * q))
  rw [mul_comm X p, mul_assoc]

private theorem symmetric_D (w : Functional) (lam : ℝ) : Symmetric w.val (D w lam) := by
  intro p q
  change w.val ((p + (Real.sqrt lam - 1) • (w.val p • (1 : Poly))) * q) =
    w.val (p * (q + (Real.sqrt lam - 1) • (w.val q • (1 : Poly))))
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
    map_add, map_smul, smul_eq_mul]
  rw [mul_comm (w.val p) (w.val q)]

private theorem symmetric_dad (w : Functional) (lam : ℝ) : Symmetric w.val (dad w lam) := by
  intro p q
  change w.val (D w lam (A (D w lam p)) * q) =
    w.val (p * D w lam (A (D w lam q)))
  calc
    _ = w.val (A (D w lam p) * D w lam q) := symmetric_D w lam _ _
    _ = w.val (D w lam p * A (D w lam q)) := symmetric_A w.val _ _
    _ = _ := symmetric_D w lam _ _

private theorem symmetric_pow {w : Poly →ₗ[ℝ] ℝ} {T : End}
    (hT : Symmetric w T) (n : ℕ) : Symmetric w (T ^ n) := by
  induction n with
  | zero => simp [Symmetric]
  | succ n ih =>
      intro p q
      calc
        w ((T ^ (n + 1)) p * q) = w (T ((T ^ n) p) * q) := by
          rw [pow_succ', Module.End.mul_apply]
        _ = w ((T ^ n) p * T q) := hT _ _
        _ = w (p * (T ^ n) (T q)) := ih _ _
        _ = w (p * (T ^ (n + 1)) q) := by rw [pow_succ, Module.End.mul_apply]

private theorem symmetric_aeval {w : Poly →ₗ[ℝ] ℝ} {T : End}
    (hT : Symmetric w T) (f : Poly) : Symmetric w (aeval T f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg =>
      intro p q
      simp only [map_add, LinearMap.add_apply, add_mul, mul_add, hf p q, hg p q]
  | monomial n c =>
      rw [Polynomial.aeval_monomial]
      intro p q
      change w ((c • (T ^ n) p) * q) = w (p * (c • (T ^ n) q))
      rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, symmetric_pow hT n p q]

/-- The moments of a symmetric operator in the vector 1 define a normalized functional. -/
private def operatorFunctional (w : Functional) (T : End) : Functional :=
  ⟨w.val.comp ((LinearMap.applyₗ (R := ℝ) (1 : Poly)).comp (aeval T).toLinearMap),
    by
      change w.val ((aeval T (1 : Poly)) 1) = 1
      rw [show aeval T (1 : Poly) = (1 : End) from map_one (aeval T)]
      exact w.property⟩

@[simp] private theorem operatorFunctional_apply (w : Functional) (T : End) (f : Poly) :
    (operatorFunctional w T).val f = w.val ((aeval T f) 1) := rfl

private theorem operatorFunctional_positive {w : Functional} (hw : Positive w) {T : End}
    (hT : Symmetric w.val T) : Positive (operatorFunctional w T) := by
  intro f
  rw [operatorFunctional_apply, map_pow, pow_two, Module.End.mul_apply]
  calc
    0 ≤ w.val (((aeval T f) 1) ^ 2) := hw _
    _ = w.val ((aeval T f) ((aeval T f) 1)) := by
      rw [pow_two, ← symmetric_aeval hT f ((aeval T f) 1) 1, mul_one]

/-- Every polynomial square has nonnegative expectation for the moments of DAD. -/
private theorem dad_polynomial_square_nonneg {w : Functional} (hw : Positive w) (lam : ℝ) :
    Positive (operatorFunctional w (dad w lam)) :=
  operatorFunctional_positive hw (symmetric_dad w lam)

@[simp] private theorem dad_moment (w : Functional) (lam : ℝ) (n : ℕ) :
    (operatorFunctional w (dad w lam)).val (X ^ n) = w.val ((dad w lam ^ n) 1) := by
  rw [operatorFunctional_apply, Polynomial.aeval_X_pow]

private def R (w : Functional) (lam : ℝ) : End := 1 + (lam - 1) • P w

private theorem rankOne_step (w : Functional) (lam : ℝ) (p : Poly) :
    (A * R w lam) p = X * p + ((lam - 1) * w.val p) • X := by
  change X * (p + (lam - 1) • (w.val p • (1 : Poly))) = _
  rw [mul_add, mul_smul_comm, mul_smul_comm, mul_one, mul_smul]

/-- The original moments. -/
private def a (w : Functional) (n : ℕ) : ℝ := w.val (X ^ n)

/-- The moments of the rank-one update in the vector 1. -/
private def b (w : Functional) (lam : ℝ) (n : ℕ) : ℝ := w.val (((A * R w lam) ^ n) 1)

@[simp] private theorem b_zero (w : Functional) (lam : ℝ) : b w lam 0 = 1 := by
  simp [b]

private def mixedMoment (w : Functional) (lam : ℝ) (n k : ℕ) : ℝ :=
  w.val (X ^ k * (((A * R w lam) ^ n) 1))

private theorem mixedMoment_succ (w : Functional) (lam : ℝ) (n k : ℕ) :
    mixedMoment w lam (n + 1) k =
      mixedMoment w lam n (k + 1) + ((lam - 1) * b w lam n) * a w (k + 1) := by
  unfold mixedMoment b a
  rw [pow_succ' (A * R w lam), Module.End.mul_apply, rankOne_step, mul_add,
    map_add, mul_smul_comm, map_smul, smul_eq_mul, pow_succ X k,
    mul_assoc (X ^ k) X, mul_assoc (lam - 1)]

private theorem mixedMoment_eq_sum (w : Functional) (lam : ℝ) (n k : ℕ) :
    mixedMoment w lam n k =
      a w (k + n) + (lam - 1) * ∑ j ∈ Finset.range n, b w lam j * a w (k + n - j) := by
  induction n generalizing k with
  | zero => simp [mixedMoment, a]
  | succ n ih =>
    rw [mixedMoment_succ, ih, Finset.sum_range_succ, mul_add]
    rw [show k + 1 + n = k + (n + 1) by omega,
      show k + (n + 1) - n = k + 1 by omega, ← mul_assoc]
    rw [add_assoc]

/-- Finite triangular recurrence for the rank-one moments. -/
private theorem b_recurrence (w : Functional) (lam : ℝ) (n : ℕ) :
    b w lam (n + 1) =
      a w (n + 1) + (lam - 1) * ∑ j ∈ Finset.range (n + 1), b w lam j * a w (n + 1 - j) := by
  simpa [mixedMoment, b] using mixedMoment_eq_sum w lam (n + 1) 0

private theorem R_apply (w : Functional) (lam : ℝ) (p : Poly) :
    R w lam p = p + ((lam - 1) * w.val p) • (1 : Poly) := by
  change p + (lam - 1) • (w.val p • (1 : Poly)) = _
  rw [mul_smul]

private theorem D_apply (w : Functional) (lam : ℝ) (p : Poly) :
    D w lam p = p + ((Real.sqrt lam - 1) * w.val p) • (1 : Poly) :=
  R_apply w (Real.sqrt lam) p

private theorem apply_D (w : Functional) (lam : ℝ) (p : Poly) :
    w.val (D w lam p) = Real.sqrt lam * w.val p := by
  rw [D_apply, map_add, map_smul, w.property, smul_eq_mul, mul_one]
  ring

private theorem D_mul_D (w : Functional) {lam : ℝ} (hlam : 0 ≤ lam) :
    D w lam * D w lam = R w lam := by
  apply LinearMap.ext
  intro p
  rw [Module.End.mul_apply, D_apply, apply_D, D_apply, R_apply, add_assoc, ← add_smul]
  have hcoeff :
      (Real.sqrt lam - 1) * w.val p + (Real.sqrt lam - 1) * (Real.sqrt lam * w.val p) =
        (lam - 1) * w.val p := by
    calc
      _ = ((Real.sqrt lam)^2 - 1) * w.val p := by ring
      _ = _ := by rw [Real.sq_sqrt hlam]
  rw [hcoeff]

private theorem dad_pow_succ (w : Functional) {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    dad w lam ^ (n + 1) = D w lam * ((A * R w lam) ^ n * (A * D w lam)) := by
  induction n with
  | zero => simp [dad, mul_assoc]
  | succ n ih =>
    rw [pow_succ' (dad w lam) (n + 1), ih, pow_succ' (A * R w lam) n]
    conv_lhs => rw [dad, mul_assoc (D w lam) A, mul_assoc (D w lam),
      mul_assoc A, ← mul_assoc (D w lam) (D w lam), D_mul_D w hlam]
    simp only [mul_assoc]

/-- The rank-one moments agree with the symmetric DAD moments for nonnegative parameters. -/
private theorem dad_moment_eq_b (w : Functional) {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    (operatorFunctional w (dad w lam)).val (X ^ n) = b w lam n := by
  rw [dad_moment]
  cases n with
  | zero => simp [b]
  | succ n =>
    rw [dad_pow_succ w hlam, b, pow_succ (A * R w lam), Module.End.mul_apply,
      Module.End.mul_apply, apply_D, Module.End.mul_apply]
    have hR : R w lam 1 = lam • (1 : Poly) := by
      rw [R_apply, w.property, mul_one]
      nth_rw 1 [← one_smul ℝ (1 : Poly)]
      rw [← add_smul]
      congr 1
      ring
    have hD : D w lam 1 = Real.sqrt lam • (1 : Poly) := by
      rw [D_apply, w.property, mul_one]
      nth_rw 1 [← one_smul ℝ (1 : Poly)]
      rw [← add_smul]
      congr 1
      ring
    simp only [Module.End.mul_apply, hR, hD, map_smul, smul_eq_mul]
    rw [← mul_assoc, ← pow_two, Real.sq_sqrt hlam]

end

end RankOne

/-! ## Formal resolvent of the rank-one update -/

namespace Resolvent

noncomputable section

open RankOne PowerSeries
open scoped BigOperators

/-- The ordinary generating series of the original moments. -/
private def momentSeries (w : Functional) : PowerSeries ℝ := PowerSeries.mk (a w)

/-- The ordinary generating series of the rank-one moments. -/
private def rankOneSeries (w : Functional) (lam : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk (b w lam)

@[simp] private theorem constantCoeff_momentSeries (w : Functional) :
    constantCoeff (momentSeries w) = 1 := by
  simp [momentSeries, constantCoeff_mk, a, w.property]

/-- The series K in the representation M = (1 - K)⁻¹. -/
private def K (w : Functional) : PowerSeries ℝ :=
  1 - PowerSeries.invOfUnit (momentSeries w) 1

@[simp] private theorem constantCoeff_K (w : Functional) : constantCoeff (K w) = 0 := by
  simp [K]

private theorem coeff_rankOne_mul_centered (w : Functional) (lam : ℝ) (n : ℕ) :
    coeff (n + 1) (rankOneSeries w lam * (momentSeries w - 1)) =
      ∑ j ∈ Finset.range (n + 1), b w lam j * a w (n + 1 - j) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  have hzero : coeff 0 (momentSeries w - 1) = 0 := by
    simp [coeff_zero_eq_constantCoeff_apply]
  simp only [Nat.sub_self, hzero, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' : n + 1 - j ≠ 0 := by
    have := Finset.mem_range.mp hj
    omega
  simp [rankOneSeries, momentSeries, coeff_one, hj']

/-- The finite recurrence written as an identity of formal power series. -/
private theorem rankOneSeries_mul_denominator (w : Functional) (lam : ℝ) :
    rankOneSeries w lam * (1 - C (lam - 1) * (momentSeries w - 1)) = momentSeries w := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
      simp [coeff_zero_eq_constantCoeff_apply, rankOneSeries, constantCoeff_mk]
  | succ n =>
      rw [mul_sub, mul_one, mul_left_comm (rankOneSeries w lam), map_sub, coeff_C_mul,
        coeff_rankOne_mul_centered]
      simp only [rankOneSeries, momentSeries, coeff_mk]
      rw [b_recurrence]
      ring

/-- The rank-one moment series is the formal inverse of 1 - λK. -/
private theorem rankOneSeries_eq_inv (w : Functional) (lam : ℝ) :
    rankOneSeries w lam = (1 - C lam * K w)⁻¹ := by
  have hM : momentSeries w * PowerSeries.invOfUnit (momentSeries w) 1 = 1 :=
    PowerSeries.mul_invOfUnit _ _ (by simp)
  have hK : momentSeries w * K w = momentSeries w - 1 := by
    rw [K, mul_sub, mul_one, hM]
  have hfactor :
      momentSeries w * (1 - C lam * K w) = 1 - C (lam - 1) * (momentSeries w - 1) := by
    rw [mul_sub, mul_one, mul_left_comm (momentSeries w), hK, map_sub, map_one]
    ring
  have hden : constantCoeff (1 - C lam * K w) = 1 := by simp
  have hproduct : rankOneSeries w lam * (1 - C lam * K w) = 1 := by
    calc
      rankOneSeries w lam * (1 - C lam * K w) =
          (rankOneSeries w lam * (1 - C lam * K w)) *
            (momentSeries w * PowerSeries.invOfUnit (momentSeries w) 1) := by rw [hM, mul_one]
      _ = (rankOneSeries w lam * (momentSeries w * (1 - C lam * K w))) *
            PowerSeries.invOfUnit (momentSeries w) 1 := by ring
      _ = 1 := by rw [hfactor, rankOneSeries_mul_denominator, hM]
  have hne : constantCoeff (1 - C lam * K w) ≠ 0 := by rw [hden]; exact one_ne_zero
  exact (PowerSeries.eq_inv_iff_mul_eq_one hne).2 hproduct

/-- Each coefficient of the inverse is the corresponding rank-one moment. -/
private theorem coeff_inv_one_sub_C_mul_K (w : Functional) (lam : ℝ) (n : ℕ) :
    coeff n ((1 - C lam * K w)⁻¹) = b w lam n := by
  rw [← rankOneSeries_eq_inv]
  exact coeff_mk _ _

/-- For nonnegative λ the same coefficients are moments of the symmetric DAD operator. -/
private theorem coeff_inv_eq_dad_moment (w : Functional) {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) :
    coeff n ((1 - C lam * K w)⁻¹) =
      (operatorFunctional w (dad w lam)).val (Polynomial.X ^ n) := by
  rw [coeff_inv_one_sub_C_mul_K, dad_moment_eq_b w hlam]

private theorem choose_succ_mul (r : ℝ) (n : ℕ) :
    Ring.choose r (n + 1) * (n + 1 : ℝ) = (r - n) * Ring.choose r n := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose r (n + 1)
  rw [descPochhammer_succ_right, Polynomial.smeval_mul, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast,
    Ring.descPochhammer_eq_factorial_smul_choose r n] at h
  simp only [pow_zero, nsmul_eq_mul, mul_one, Nat.factorial_succ, Nat.cast_mul,
    Nat.cast_succ] at h
  apply mul_left_cancel₀ (show (n.factorial : ℝ) ≠ 0 by
    exact_mod_cast Nat.factorial_ne_zero n)
  linear_combination -h

private theorem coeff_derivative_mul_one_add_X (f : PowerSeries ℝ) (n : ℕ) :
    coeff n (derivative f * (1 + X)) =
      coeff (n + 1) f * (n + 1 : ℝ) + coeff n f * n := by
  have hshift : coeff n (derivative f * X) = coeff n f * n := by
    cases n with
    | zero => simp [coeff_zero_mul_X]
    | succ n => rw [coeff_succ_mul_X, coeff_derivative, Nat.cast_succ]
  rw [mul_add, mul_one, map_add, coeff_derivative, hshift]

private theorem binomialSeries_derivative (r : ℝ) :
    derivative (binomialSeries ℝ r) * (1 + X) = C r * binomialSeries ℝ r := by
  apply PowerSeries.ext
  intro n
  rw [coeff_derivative_mul_one_add_X, coeff_C_mul]
  simp only [binomialSeries_coeff, smul_eq_mul, mul_one]
  linear_combination choose_succ_mul r n

/-- The generalized binomial series agrees with the formal exponential of r log(1 + X). -/
private theorem binomialSeries_eq_exp_log (r : ℝ) :
    binomialSeries ℝ r = (exp ℝ).subst (C r * log ℝ) := by
  have hconst : constantCoeff (C r * log ℝ) = 0 := by simp
  have hsubst : HasSubst (C r * log ℝ) := HasSubst.of_constantCoeff_zero' hconst
  have hexp : derivative ((exp ℝ).subst (C r * log ℝ)) * (1 + X) =
      C r * (exp ℝ).subst (C r * log ℝ) := by
    rw [derivative_subst hsubst, derivative_exp, Derivation.leibniz, derivative_C]
    simp only [smul_eq_mul, mul_zero, add_zero]
    calc
      _ = C r * ((exp ℝ).subst (C r * log ℝ) * (derivative (log ℝ) * (1 + X))) := by ring
      _ = _ := by rw [derivative_log_mul_one_add_X, mul_one]
  have hstep (f : PowerSeries ℝ) (hf : derivative f * (1 + X) = C r * f) (n : ℕ) :
      coeff (n + 1) f * (n + 1 : ℝ) = (r - n) * coeff n f := by
    have h := congrArg (coeff n) hf
    rw [coeff_derivative_mul_one_add_X, coeff_C_mul] at h
    linear_combination h
  apply PowerSeries.ext
  intro n
  induction n with
  | zero =>
      rw [coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply,
        binomialSeries_constantCoeff, constantCoeff_eq,
        constantCoeff_subst_of_constantCoeff_zero hconst, constantCoeff_exp, map_one]
  | succ n ih =>
      apply mul_right_cancel₀ (show (n + 1 : ℝ) ≠ 0 by
        exact_mod_cast Nat.succ_ne_zero n)
      rw [hstep _ (binomialSeries_derivative r), hstep _ hexp, ih]

end

end Resolvent

end D5.S3.Analytic.ChammamHermiteIndex
