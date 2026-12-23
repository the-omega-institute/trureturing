/- GID: D5/S3/Combinatorics/Permutation/Cayley/Song1122Integral
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/Cayley/Song1122Integral
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integrating divided powers over polynomial thresholds. -/

module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

namespace Song1122.Threshold

open scoped Polynomial
open Polynomial

section Integral

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The polynomial antiderivative with zero constant term. -/
noncomputable def primitive : R[X] →+ R[X] where
  toFun p := p.sum fun n a => monomial (n + 1) (a * algebraMap ℚ R (n + 1 : ℚ)⁻¹)
  map_zero' := sum_zero_index _
  map_add' p q := sum_add_index p q _ (fun _ => by simp) (fun _ _ _ => by simp [add_mul])

theorem primitive_monomial (n : ℕ) (a : R) :
    primitive R (monomial n a) =
      monomial (n + 1) (a * algebraMap ℚ R (n + 1 : ℚ)⁻¹) :=
by
  exact sum_monomial_index a (fun i c => monomial (i + 1)
    (c * algebraMap ℚ R (i + 1 : ℚ)⁻¹)) (by rw [zero_mul, monomial_zero_right])

theorem derivative_primitive (p : R[X]) : derivative (primitive R p) = p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, derivative_add, hp, hq]
  | monomial n a =>
    rw [primitive_monomial, derivative_monomial, Nat.add_sub_cancel]
    congr 1
    rw [mul_assoc, ← map_natCast (algebraMap ℚ R), ← map_mul]
    have hn : ((n+1 : ℕ) : ℚ) ≠ 0 := by positivity
    rw [Nat.cast_succ] at hn ⊢
    rw [inv_mul_cancel₀ hn, map_one, mul_one]

/-- Evaluation at the upper and lower limits of the polynomial antiderivative. -/
public noncomputable def integrate (a b : R) : R[X] →+ R :=
  ((evalRingHom b).toAddMonoidHom - (evalRingHom a).toAddMonoidHom).comp (primitive R)

theorem integrate_apply (a b : R) (p : R[X]) :
    integrate R a b p = (primitive R p).eval b - (primitive R p).eval a := rfl

theorem integrate_C_mul (a b c : R) (p : R[X]) :
    integrate R a b (C c * p) = c * integrate R a b p := by
  have hp : primitive R (C c * p) = C c * primitive R p := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => rw [mul_add, map_add, map_add, hp, hq, mul_add]
    | monomial n r =>
      rw [C_mul_monomial, primitive_monomial, primitive_monomial, C_mul_monomial, mul_assoc]
  simp only [integrate_apply, hp, eval_mul, eval_C, mul_sub]

theorem integrate_derivative [HasUniqueDiv R] (a b : R) (p : R[X]) :
    integrate R a b p.derivative = p.eval b - p.eval a := by
  have h : derivative (primitive R p.derivative - p) = 0 := by
    rw [derivative_sub, derivative_primitive, sub_self]
  have hc := Polynomial.eq_C_of_derivative_eq_zero h
  have ha := congrArg (eval a) hc
  have hb := congrArg (eval b) hc
  simp only [eval_sub, eval_C] at ha hb
  rw [integrate_apply]
  exact sub_eq_sub_iff_sub_eq_sub.mpr (hb.trans ha.symm)

end Integral

section DividedPowers

variable {R : Type*} [CommRing R] [Algebra ℚ R]

@[expose] public noncomputable def dividedPower (p : R) (k : ℕ) : R :=
  p ^ k * algebraMap ℚ R (k.factorial : ℚ)⁻¹

theorem dividedPower_zero (p : R) : dividedPower p 0 = 1 := by simp [dividedPower]

private theorem factorial_inv_succ (k : ℕ) :
    (k + 1 : ℚ) * ((k + 1).factorial : ℚ)⁻¹ = (k.factorial : ℚ)⁻¹ := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp

theorem derivative_dividedPower (p : R[X]) (k : ℕ) :
    derivative (dividedPower p (k + 1)) = derivative p * dividedPower p k := by
  have hcoeff (q : ℚ) : algebraMap ℚ R[X] q = C (algebraMap ℚ R q) := rfl
  rw [dividedPower, hcoeff, derivative_mul, derivative_C, mul_zero, add_zero, derivative_pow_succ]
  unfold dividedPower
  rw [← factorial_inv_succ k, hcoeff, map_mul, map_mul]
  simp only [map_add, map_natCast, map_one]
  ring

theorem choose_mul_dividedPower (p : R) (i j : ℕ) :
    ((i + j).choose i : R) * dividedPower p (i + j) =
      dividedPower p i * dividedPower p j := by
  have hc := congrArg (fun k : ℕ => (k : ℚ)) (Nat.add_choose_mul_factorial_mul_factorial i j)
  push_cast at hc
  rw [← Nat.choose_symm_add (a := i) (b := j)] at hc
  have hq : ((i + j).choose i : ℚ) * ((i + j).factorial : ℚ)⁻¹ =
      (i.factorial : ℚ)⁻¹ * (j.factorial : ℚ)⁻¹ := by
    field_simp
    exact hc
  have hR := congrArg (algebraMap ℚ R) hq
  simp only [map_mul, map_natCast] at hR
  simp only [dividedPower, pow_add]
  linear_combination (p ^ i * p ^ j) * hR

theorem dividedPower_add (p q : R) (n : ℕ) :
    dividedPower (p + q) n =
      ∑ i ∈ Finset.range (n + 1), dividedPower p i * dividedPower q (n - i) := by
  unfold dividedPower
  rw [add_pow, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  have hdecomp : i + (n - i) = n := by omega
  have hf := choose_mul_dividedPower (1 : R) i (n-i)
  simp only [dividedPower, hdecomp, one_pow, one_mul] at hf
  linear_combination (p^i * q^(n-i)) * hf

private theorem eval_dividedPower (p : R[X]) (k : ℕ) (a : R) :
    (dividedPower p k).eval a = dividedPower (p.eval a) k := by
  unfold dividedPower
  change (p ^ k * C (algebraMap ℚ R (k.factorial : ℚ)⁻¹)).eval a = _
  rw [eval_mul, eval_pow, eval_C]

private theorem dividedPower_zero_base (k : ℕ) :
    dividedPower (0 : R) (k + 1) = 0 := by simp [dividedPower]

/-- The polynomial beta identity for the two blocks separated by the old repeat. -/
public theorem integrate_dividedPowers [HasUniqueDiv R] (a b : R) (i j : ℕ) :
    integrate R a b
      (dividedPower (X - C a) i * dividedPower (C b - X) j) =
        dividedPower (b - a) (i + j + 1) := by
  induction i generalizing j with
  | zero =>
    have hd := integrate_derivative R a b (dividedPower (C b - X) (j + 1))
    rw [derivative_dividedPower, derivative_sub, derivative_C, derivative_X] at hd
    simp only [zero_sub, neg_one_mul, map_neg, eval_dividedPower, eval_sub, eval_C, eval_X,
      sub_self, dividedPower_zero_base, zero_sub, neg_inj] at hd
    simpa only [dividedPower_zero, one_mul, Nat.zero_add] using hd
  | succ i ih =>
    have hd := integrate_derivative R a b
      (dividedPower (X - C a) (i + 1) * dividedPower (C b - X) (j + 1))
    simp only [derivative_mul, derivative_dividedPower, derivative_X, derivative_C,
      sub_zero, one_mul, zero_sub, neg_one_mul, mul_neg, ← sub_eq_add_neg, map_sub,
      eval_mul, eval_dividedPower, eval_sub, eval_C, eval_X, sub_self, dividedPower_zero_base,
      zero_mul, mul_zero, sub_zero, sub_eq_zero] at hd
    rw [← hd, ih]
    congr 1
    omega

end DividedPowers


end Song1122.Threshold
