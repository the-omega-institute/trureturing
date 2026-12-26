/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/EulerianSymbol
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/EulerianSymbol
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: Eulerian series and the initial polynomials for the two root clusters. -/

import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Tactic.Ring
import D5.S3.LinearAlgebra.Matrix.Toeplitz.CoefficientAlgebra
import D5.S3.LinearAlgebra.Matrix.Toeplitz.DayFormula
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Algebra.Polynomial.FieldDivision

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

open scoped Polynomial PowerSeries

namespace EulerianToeplitz

variable {K : Type*} [Field K]

/-- Eulerian polynomial A_{k+1}, with the index shifted to start at A_1. -/
noncomputable def eulerian : ℕ → K[X]
  | 0 => 1
  | k + 1 => (1 + Polynomial.C ((k + 1 : ℕ) : K) * Polynomial.X) * eulerian k +
      Polynomial.X * (1 - Polynomial.X) * (eulerian k).derivative

theorem natDegree_eulerian_le (k : ℕ) : (eulerian (K := K) k).natDegree ≤ k := by
  induction k with
  | zero => simp [eulerian]
  | succ k ih =>
    rw [eulerian]
    refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine Polynomial.natDegree_mul_le.trans ?_
      have h : (1 + Polynomial.C ((k + 1 : ℕ) : K) * Polynomial.X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact Polynomial.natDegree_mul_le.trans (by simp)
      omega
    · have hX : (Polynomial.X * (1 - Polynomial.X) : K[X]).natDegree ≤ 2 := by
        refine Polynomial.natDegree_mul_le.trans ?_
        have h : (1 - Polynomial.X : K[X]).natDegree ≤ 1 := by
          exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
        simp only [Polynomial.natDegree_X]
        omega
      by_cases hzero : (eulerian (K := K) k).natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hzero, Polynomial.derivative_C, mul_zero]
        simp
      · have hD := Polynomial.natDegree_derivative_le (eulerian (K := K) k)
        exact Polynomial.natDegree_mul_le.trans (by omega)

private noncomputable def powers (k : ℕ) (a : K) : K⟦X⟧ :=
  PowerSeries.mk fun n => (n : K) ^ (k + 1) * a ^ n

private theorem mul_derivative_powers (k : ℕ) :
    PowerSeries.X * PowerSeries.derivative (powers k (1 : K)) = powers (k + 1) 1 := by
  ext n
  cases n with
  | zero => simp [powers, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [mul_comm, ← pow_one (PowerSeries.X : K⟦X⟧),
      PowerSeries.coeff_mul_X_pow, PowerSeries.coeff_derivative]
    simp [powers, pow_succ]

private theorem derivative_one_sub_X_pow (n : ℕ) :
    PowerSeries.derivative ((1 - PowerSeries.X : K⟦X⟧) ^ (n + 1)) =
      -((n + 1 : ℕ) • (1 - PowerSeries.X : K⟦X⟧) ^ n) := by
  rw [Derivation.leibniz_pow]
  simp [smul_eq_mul, nsmul_eq_mul]

private theorem powers_mul_unscaled (k : ℕ) :
    powers k (1 : K) * (1 - PowerSeries.X) ^ (k + 2) =
      PowerSeries.X * ((eulerian k : K[X]) : K⟦X⟧) := by
  induction k with
  | zero =>
    let g : K⟦X⟧ := PowerSeries.mk fun _ => 1
    have hg : g * (1 - PowerSeries.X) = 1 := PowerSeries.mk_one_mul_one_sub_eq_one K
    have hderiv := congrArg (fun f : K⟦X⟧ => PowerSeries.derivative f) hg
    simp only [Derivation.leibniz, smul_eq_mul, map_sub, PowerSeries.derivative_one,
      PowerSeries.derivative_X, zero_sub, mul_neg, mul_one] at hderiv
    have hpoly : PowerSeries.derivative g * (1 - PowerSeries.X) = g := by
      linear_combination hderiv
    have hpower : powers 0 (1 : K) = PowerSeries.X * PowerSeries.derivative g := by
      ext n
      cases n with
      | zero => simp [powers, PowerSeries.coeff_zero_eq_constantCoeff_apply]
      | succ n =>
        rw [mul_comm, ← pow_one (PowerSeries.X : K⟦X⟧), PowerSeries.coeff_mul_X_pow,
          PowerSeries.coeff_derivative]
        simp [g, powers]
    simp only [eulerian, Polynomial.coe_one, mul_one, hpower, pow_succ, pow_zero, one_mul]
    linear_combination PowerSeries.X * (1 - PowerSeries.X) * hpoly + PowerSeries.X * hg
  | succ k ih =>
    have hd := congrArg (fun f : K⟦X⟧ => PowerSeries.derivative f) ih
    simp only [Derivation.leibniz, smul_eq_mul, derivative_one_sub_X_pow,
      nsmul_eq_mul, PowerSeries.derivative_coe, PowerSeries.derivative_X,
      mul_one] at hd
    simp only [eulerian, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul,
      Polynomial.coe_one, Polynomial.coe_X, Polynomial.coe_C]
    rw [← mul_derivative_powers k]
    simp only [show k + 1 + 2 = (k + 2) + 1 by omega, pow_succ _ (k + 2),
      show k + 2 = (k + 1) + 1 by omega] at ih hd ⊢
    push_cast at hd ⊢
    simp only [map_add, map_one, map_natCast]
    linear_combination PowerSeries.X * (1 - PowerSeries.X) * hd +
      PowerSeries.X * ((k : K⟦X⟧) + 2) * ih

/-- Positive-tail numerator z a A_{k+1}(za). -/
noncomputable def tailNumerator (k : ℕ) (a : K) : K[X] :=
  (Polynomial.X * eulerian k).comp (Polynomial.C a * Polynomial.X)

/-- The outer denominator of the damped symbol. -/
noncomputable def outerDen (k : ℕ) (a : K) : K[X] :=
  (1 - Polynomial.C a * Polynomial.X) ^ (k + 2)

private theorem rescale_coe (p : K[X]) (a : K) :
    PowerSeries.rescale a (p : K⟦X⟧) =
      (p.comp (Polynomial.C a * Polynomial.X) : K[X]) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [Polynomial.add_comp, hp, hq]
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp,
      Polynomial.X_comp, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow,
      Polynomial.coe_X, map_mul, map_pow, PowerSeries.rescale_X]
    have hc : PowerSeries.rescale a (PowerSeries.C c) = PowerSeries.C c := by
      ext i
      by_cases hi : i = 0 <;> simp [PowerSeries.coeff_rescale, PowerSeries.coeff_C, hi]
    rw [hc]

@[simp] private theorem outerDen_coeff_zero (k : ℕ) (a : K) : (outerDen k a).coeff 0 = 1 := by
  rw [Polynomial.coeff_zero_eq_eval_zero]
  simp [outerDen]

/-- The exact coefficient formula for the one-sided Eulerian rational series. -/
private theorem coeff_tailSeries (k n : ℕ) (a : K) :
    PowerSeries.coeff n
      ((tailNumerator k a : K⟦X⟧) * (outerDen k a : K⟦X⟧)⁻¹) =
      (n : K) ^ (k + 1) * a ^ n := by
  have h := congrArg (PowerSeries.rescale a) (powers_mul_unscaled (K := K) k)
  have hp : PowerSeries.rescale a (powers k (1 : K)) = powers k a := by
    ext i
    simp [powers, PowerSeries.coeff_rescale, mul_comm]
  have hn : PowerSeries.rescale a (PowerSeries.X * ((eulerian k : K[X]) : K⟦X⟧)) =
      (tailNumerator k a : K⟦X⟧) := by
    rw [← Polynomial.coe_X, ← Polynomial.coe_mul, rescale_coe]
    rfl
  rw [map_mul, map_pow, map_sub, map_one, PowerSeries.rescale_X, hp, hn] at h
  have hmul : powers k a * (outerDen k a : K⟦X⟧) = (tailNumerator k a : K⟦X⟧) := by
    simpa [outerDen] using h
  have hv : PowerSeries.constantCoeff (outerDen k a : K⟦X⟧) ≠ 0 := by simp
  rw [← (PowerSeries.eq_mul_inv_iff_mul_eq hv).2 hmul, powers, PowerSeries.coeff_mk]

end EulerianToeplitz

end

section

open Polynomial RationalToeplitz
open scoped Polynomial PowerSeries

namespace EulerianToeplitz

variable {K : Type*} [Field K]

/-- The inner denominator (z-a)^{k+2}. -/
noncomputable def innerDen (k : ℕ) (a : K) : K[X] := (X - C a) ^ (k + 2)

/-- The proper numerator for the tail expanded in z⁻¹. -/
noncomputable def innerNumerator (k : ℕ) (a : K) : K[X] :=
  reflect (k + 2) (tailNumerator k a)

/-- The Eulerian symbol numerator over the common denominator u v. -/
noncomputable def symbolNumerator (k : ℕ) (a x : K) : K[X] :=
  outerDen k a * innerNumerator k a +
    innerDen k a * (tailNumerator k a + C x * outerDen k a)

theorem innerDen_monic (k : ℕ) (a : K) : (innerDen k a).Monic :=
  (monic_X_sub_C a).pow _

@[simp] theorem innerDen_natDegree (k : ℕ) (a : K) :
    (innerDen k a).natDegree = k + 2 := by
  simp [innerDen, natDegree_pow]

private theorem natDegree_C_mul_X_le (a : K) : (C a * X).natDegree ≤ 1 :=
  natDegree_mul_le.trans (by simp)

theorem tailNumerator_natDegree_le (k : ℕ) (a : K) :
    (tailNumerator k a).natDegree ≤ k + 1 := by
  refine natDegree_comp_le.trans (?_ : _ ≤ k + 1)
  have h := (natDegree_mul_le (p := X) (q := eulerian (K := K) k)).trans
    (Nat.add_le_add_left (natDegree_eulerian_le (K := K) k) X.natDegree)
  simp only [natDegree_X] at h
  exact (Nat.mul_le_mul h (natDegree_C_mul_X_le a)).trans (by simp [Nat.add_comm])

theorem innerNumerator_natDegree_le (k : ℕ) (a : K) :
    (innerNumerator k a).natDegree ≤ k + 1 := by
  have h := tailNumerator_natDegree_le k a
  have h₀ : (tailNumerator k a).coeff 0 = 0 := by
    rw [coeff_zero_eq_eval_zero]
    simp [tailNumerator, eval_comp]
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [innerNumerator, coeff_reflect]
  rcases eq_or_lt_of_le (show k + 2 ≤ i by omega) with heq | hlt
  · rw [← heq, revAt_le le_rfl, Nat.sub_self, h₀]
  · change (tailNumerator k a).coeff (revAtFun (k + 2) i) = 0
    rw [revAtFun, ite_eq_right (not_le_of_gt hlt)]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

private theorem outerDen_natDegree_le (k : ℕ) (a : K) :
    (outerDen k a).natDegree ≤ k + 2 := by
  have h : (1 - C a * X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) (natDegree_C_mul_X_le a))
  exact natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (k + 2) h)

theorem symbolNumerator_natDegree_le (k : ℕ) (a x : K) :
    (symbolNumerator k a x).natDegree ≤ (k + 2) + (k + 2) := by
  have hv := outerDen_natDegree_le k a
  have ha := innerNumerator_natDegree_le k a
  have hh : (tailNumerator k a + C x * outerDen k a).natDegree ≤ k + 2 :=
    natDegree_add_le_of_degree_le ((tailNumerator_natDegree_le k a).trans (by omega))
      (natDegree_mul_le.trans (by simpa using hv))
  exact natDegree_add_le_of_degree_le
    (natDegree_mul_le.trans (Nat.add_le_add hv (ha.trans (by omega))))
    (natDegree_mul_le.trans (by simpa using Nat.add_le_add_left hh (k + 2)))

private theorem reflect_inner_linear (a : K) :
    reflect 1 (X - C a) = 1 - C a * X := by
  rw [reflect_sub, reflect_C, pow_one, ← pow_one (X : K[X]), reflect_monomial,
    revAt_le le_rfl, Nat.sub_self, pow_zero, pow_one]

private theorem innerDen_reverse (k : ℕ) (a : K) : (innerDen k a).reverse = outerDen k a := by
  have h (r : ℕ) : reflect r ((X - C a) ^ r) = (1 - C a * X) ^ r := by
    induction r with
    | zero =>
      simp only [pow_zero]
      rw [← C_1, reflect_C, pow_zero, mul_one]
    | succ r ih =>
      rw [pow_succ, reflect_mul _ _ (by simp [natDegree_pow]) (natDegree_X_sub_C a).le,
        ih, reflect_inner_linear, pow_succ]
  rw [reverse, innerDen_natDegree]
  exact h (k + 2)

private theorem reflect_innerNumerator (k : ℕ) (a : K) :
    reflect (k + 2) (innerNumerator k a) = tailNumerator k a := by
  ext i
  rw [innerNumerator, coeff_reflect, coeff_reflect, revAt_invol]

theorem exists_inverse_mod_inner {a : K} (ha : 1 - a * a ≠ 0) (k : ℕ) :
    ∃ b : K[X], innerDen k a ∣ b * outerDen k a - 1 := by
  have hcop : IsCoprime (X - C a) (1 - C a * X) := by
    refine ⟨C ((1 - a * a)⁻¹ * a), C ((1 - a * a)⁻¹), ?_⟩
    calc
      _ = C ((1 - a * a)⁻¹) * C (1 - a * a) := by simp only [map_mul, map_sub, map_one]; ring
      _ = 1 := by rw [← map_mul, inv_mul_cancel₀ ha, map_one]
  obtain ⟨c, b, h⟩ := hcop.pow (m := k + 2) (n := k + 2)
  change c * innerDen k a + b * outerDen k a = 1 at h
  refine ⟨b, -c, ?_⟩
  linear_combination h

/-- Both Laurent tails have the same power coefficients, with the diagonal
coming from the separate constant summand x. -/
private theorem rationalCoeff_symbol (k : ℕ) (a x : K) {b : K[X]}
    (hb : innerDen k a ∣ b * outerDen k a - 1) (i : ℤ) :
    rationalCoeff (innerDen k a) (outerDen k a) b (symbolNumerator k a x) i =
      if i = 0 then x else (i.natAbs : K) ^ (k + 1) * a ^ i.natAbs := by
  have hu := innerDen_monic k a
  have hv : (outerDen k a).coeff 0 ≠ 0 := by simp
  have hproper : (innerNumerator k a).degree < (innerDen k a).degree := by
    rw [degree_eq_natDegree hu.ne_zero, innerDen_natDegree]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr
      ((innerNumerator_natDegree_le k a).trans_lt (Nat.lt_succ_self (k + 1))))
  cases i with
  | ofNat i =>
    have hc : PowerSeries.constantCoeff (outerDen k a : K⟦X⟧) ≠ 0 := hv
    rw [symbolNumerator, rationalCoeff, positiveSeries_of_split hu hb hproper,
      Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, add_mul, mul_assoc,
      PowerSeries.mul_inv_cancel _ hc, mul_one,
      map_add, coeff_tailSeries, PowerSeries.coeff_C]
    cases i with
    | zero => simp
    | succ i =>
      have hi : (Int.ofNat (i + 1)) ≠ 0 := by intro h; cases h
      simp only [ite_eq_right (Nat.succ_ne_zero i), add_zero, ite_eq_right hi]
      rfl
  | negSucc j =>
    rw [symbolNumerator, rationalCoeff_negSucc_of_split hu hb hv hproper,
      innerDen_natDegree, reflect_innerNumerator, innerDen_reverse, coeff_tailSeries]
    rfl

/-- The damped matrix, indexed in the Toeplitz convention i-j. -/
def dampedMatrix {K : Type*} [CommRing K] (k n : ℕ) (a x : K) : Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j =>
    if i = j then x else
      (((i : ℤ) - (j : ℤ)).natAbs : K) ^ (k + 1) * a ^ ((i : ℤ) - (j : ℤ)).natAbs

theorem rationalToeplitz_eq_dampedMatrix (k n : ℕ) (a x : K) {b : K[X]}
    (hb : innerDen k a ∣ b * outerDen k a - 1) :
    (Matrix.of fun i j : Fin n =>
      rationalCoeff (innerDen k a) (outerDen k a) b (symbolNumerator k a x)
        ((i : ℤ) - (j : ℤ))) = dampedMatrix k n a x := by
  ext i j
  rw [Matrix.of_apply, rationalCoeff_symbol k a x hb]
  simp [dampedMatrix, sub_eq_zero, Fin.ext_iff]

end EulerianToeplitz

end

section

open Polynomial Filter
open scoped Polynomial Topology

namespace EulerianToeplitz

variable {K : Type*} [Field K]

/-- The original determinant D_n(x), with undamped spacing and diagonal x. -/
noncomputable def originalDet (p n : ℕ) (x : K) : K :=
  (Matrix.of fun i j : Fin n =>
    if i = j then x else (((i : ℤ) - (j : ℤ)).natAbs : K) ^ p).det

end EulerianToeplitz

end

section

open Polynomial
open scoped Polynomial

namespace EulerianToeplitz

variable {K : Type*} [Field K]

theorem eval_one_eulerian (k : ℕ) :
    (eulerian (K := K) k).eval 1 = ((k + 1).factorial : K) := by
  induction k with
  | zero => simp [eulerian]
  | succ k ih =>
    rw [eulerian, Nat.factorial_succ (k + 1)]
    simp [ih, Nat.cast_add, add_comm]

@[simp] theorem coeff_zero_eulerian (k : ℕ) : (eulerian (K := K) k).coeff 0 = 1 := by
  induction k with
  | zero => simp [eulerian]
  | succ k ih => simpa [eulerian, coeff_zero_eq_eval_zero] using ih

private theorem coeff_eulerian_succ_succ (k j : ℕ) :
    (eulerian (K := K) (k + 1)).coeff (j + 1) =
      ((j : K) + 2) * (eulerian (K := K) k).coeff (j + 1) +
      ((k : K) + 1 - j) * (eulerian (K := K) k).coeff j := by
  rw [eulerian, add_mul, one_mul, mul_assoc (C _), mul_sub, mul_one, sub_mul,
    mul_assoc X X]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_mul, coeff_derivative]
  cases j with
  | zero =>
    simp only [Nat.cast_zero, Nat.cast_add, Nat.cast_one, coeff_X_mul_zero]
    ring
  | succ j =>
    simp only [Nat.cast_succ, coeff_X_mul, coeff_derivative]
    ring

theorem reflect_eulerian (k : ℕ) : reflect k (eulerian (K := K) k) = eulerian k := by
  induction k with
  | zero => simp [eulerian]
  | succ k ih =>
    have symm (i : ℕ) (hi : i ≤ k) :
        (eulerian (K := K) k).coeff (k - i) = (eulerian (K := K) k).coeff i := by
      simpa only [coeff_reflect, revAt_le hi] using congrArg (fun f : K[X] => f.coeff i) ih
    have htop : (eulerian (K := K) (k + 1)).coeff (k + 1) = 1 := by
      have hz : (eulerian (K := K) k).coeff (k + 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt ((natDegree_eulerian_le k).trans_lt (Nat.lt_succ_self _))
      have h₀ := symm 0 (Nat.zero_le k)
      rw [Nat.sub_zero, coeff_zero_eulerian] at h₀
      rw [coeff_eulerian_succ_succ, hz, h₀]
      ring
    ext i
    rw [coeff_reflect]
    by_cases hi : i ≤ k + 1
    · rw [revAt_le hi]
      rcases i with _ | i
      · simpa only [Nat.sub_zero, coeff_zero_eulerian] using htop
      by_cases hk : i = k
      · subst i
        rw [Nat.sub_self, coeff_zero_eulerian, htop]
      have hil : i + 1 ≤ k := by omega
      have hleft : k + 1 - (i + 1) = (k - (i + 1)) + 1 := by omega
      have hnext : k - (i + 1) + 1 = k - i := by omega
      rw [hleft, coeff_eulerian_succ_succ, coeff_eulerian_succ_succ,
        hnext, symm i (by omega), symm (i + 1) hil, Nat.cast_sub hil]
      push_cast
      ring
    · have hrev : revAt (k + 1) i = i := by
        change revAtFun (k + 1) i = i
        simp [revAtFun, hi]
      rw [hrev]

@[simp] private theorem tailNumerator_one (k : ℕ) :
    tailNumerator k (1 : K) = X * eulerian k := by
  simp [tailNumerator]

private theorem innerNumerator_one (k : ℕ) : innerNumerator k (1 : K) = X * eulerian k := by
  rw [innerNumerator, tailNumerator_one, show k + 2 = 2 + k by omega,
    reflect_mul _ _ (by simp) (natDegree_eulerian_le k), reflect_eulerian]
  have h : reflect 2 (X : K[X]) = X := by
    simpa using (reflect_monomial 2 1 (R := K))
  rw [h]

/-- The literal distant-root factor Qₓ(z) from (121), with r = k + 2. -/
noncomputable def distantFactor (k : ℕ) (x : K) : K[X] :=
  C x * (1 - X) ^ (k + 2) + 2 * X * eulerian k

theorem symbolNumerator_one (k : ℕ) (hk : Even (k + 2)) (x : K) :
    symbolNumerator k 1 x = (1 - X) ^ (k + 2) * distantFactor k x := by
  have hu : innerDen k (1 : K) = (1 - X) ^ (k + 2) := by
    have heq : X - C (1 : K) = -(1 - X) := by simp
    unfold innerDen
    rw [heq, hk.neg_pow]
  simp only [symbolNumerator, hu, outerDen, map_one, one_mul, innerNumerator_one,
    tailNumerator_one, distantFactor]
  ring

end EulerianToeplitz

end

section

open Polynomial
open scoped Polynomial

namespace EulerianToeplitz

variable {K : Type*} [Field K]

private noncomputable def extendedTail {A : Type*} [CommRing A]
    (f : K →+* A) (k : ℕ) (a : A) : A[X] :=
  (X * (eulerian k).map f).comp (C a * X)

private noncomputable def extendedSymbol {A : Type*} [CommRing A]
    (f : K →+* A) (k : ℕ) (a x : A) : A[X] :=
  let v := (1 - C a * X) ^ (k + 2)
  let n := extendedTail f k a
  v * reflect (k + 2) n + (X - C a) ^ (k + 2) * (n + C x * v)

private theorem extendedTail_map {A B : Type*} [CommRing A] [CommRing B]
    (f : K →+* A) (g : A →+* B) (k : ℕ) (a : A) :
    (extendedTail f k a).map g = extendedTail (g.comp f) k (g a) := by
  simp [extendedTail, map_comp, map_map]

private theorem extendedSymbol_map {A B : Type*} [CommRing A] [CommRing B]
    (f : K →+* A) (g : A →+* B) (k : ℕ) (a x : A) :
    (extendedSymbol f k a x).map g = extendedSymbol (g.comp f) k (g a) (g x) := by
  simp only [extendedSymbol, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_sub, Polynomial.map_one, map_X, map_C, ← reflect_map, extendedTail_map]

private theorem extendedSymbol_id (k : ℕ) (a x : K) :
    extendedSymbol (RingHom.id K) k a x = symbolNumerator k a x := by
  simp [extendedSymbol, extendedTail, symbolNumerator, innerNumerator, innerDen, tailNumerator,
    outerDen]

/-- View the shifted numerator as a polynomial in η with coefficients in K[y]. -/
noncomputable def shiftedSymbol (k : ℕ) (x : K) : K[X][X] :=
  (extendedSymbol (C.comp C) k (1 - X) (C (C x)) : K[X][X][X]).eval (1 + X * C X)

/-- Specializing η leaves precisely the original numerator composed with z = 1 + ηy. -/
theorem eval_shiftedSymbol (k : ℕ) (x η : K) :
    (shiftedSymbol k x).eval (C η) =
      (symbolNumerator k (1 - η) x).comp (1 + C η * X) := by
  let g : K[X][X] →+* K[X] := evalRingHom (C η)
  have hcomp : g.comp (C.comp C) = (C : K →+* K[X]) := by
    ext c
    simp [g]
  have hmap := extendedSymbol_map (C.comp (C : K →+* K[X])) g k (1 - X) (C (C x))
  rw [hcomp] at hmap
  have hparam : g (1 - X) = C (1 - η) := by simp [g]
  have hx : g (C (C x)) = C x := by simp [g]
  have harg : g (1 + X * C X) = 1 + C η * X := by simp [g]
  change g ((extendedSymbol (C.comp C) k (1 - X) (C (C x))).eval (1 + X * C X)) = _
  have hbase :
      (extendedSymbol (RingHom.id K) k (1 - η) x).map C =
        extendedSymbol C k (C (1 - η)) (C x) := by
    simpa only [RingHom.comp_id] using
      extendedSymbol_map (RingHom.id K) (C : K →+* K[X]) k (1 - η) x
  rw [← eval_map_apply, harg, hmap, hparam, hx, ← hbase, extendedSymbol_id,
    eval_map]
  rfl

/-- The initial polynomial of the near-root cluster in the y coordinate. -/
noncomputable def nearInitial (k : ℕ) : K[X] :=
  C (((k + 1).factorial : ℕ) : K) * ((1 + X) ^ (k + 2) + (1 - X) ^ (k + 2))

/-- Exact division by ηʳ, with the specialization of the quotient at η = 0. -/
theorem shiftedSymbol_factor (k : ℕ) (x : K) :
    ∃ H : K[X][X], shiftedSymbol k x = X ^ (k + 2) * H ∧ H.coeff 0 = nearInitial k := by
  let a : K[X][X] := 1 - X
  let z : K[X][X] := 1 + X * C X
  let f : K →+* K[X][X] := C.comp C
  let n := extendedTail f k a
  let v : K[X][X] := 1 - C X + X * C X
  let u : K[X][X] := 1 + C X
  let g : K[X][X] →+* K[X] := constantCoeff
  have hv : 1 - a * z = X * v := by dsimp [a, z, v]; ring
  have hu : z - a = X * u := by dsimp [a, z, u]; ring
  have hmap : n.map g = (tailNumerator k (1 : K)).map C := by
    have hf : g.comp f = (C : K →+* K[X]) := by ext c; simp [g, f]
    change (extendedTail f k a).map g = _
    rw [extendedTail_map, hf, show g a = 1 by simp [g, a],
      tailNumerator_one, Polynomial.map_mul, map_X]
    simp [extendedTail]
  have hz : g z = 1 := by simp [g, z]
  have hn : g (n.eval z) = C (((k + 1).factorial : ℕ) : K) := by
    rw [← eval_map_apply, hz, hmap, tailNumerator_one]
    simp [eval_one_eulerian]
  have hnr : g ((reflect (k + 2) n).eval z) = C (((k + 1).factorial : ℕ) : K) := by
    rw [← eval_map_apply, hz, ← reflect_map, hmap, reflect_map,
      ← innerNumerator, innerNumerator_one]
    simp [eval_one_eulerian]
  refine ⟨v ^ (k + 2) * (reflect (k + 2) n).eval z +
    u ^ (k + 2) * (n.eval z + C (C x) * (X * v) ^ (k + 2)), ?_, ?_⟩
  · change (extendedSymbol f k a (C (C x))).eval z = _
    simp only [extendedSymbol, ← show extendedTail f k a = n from rfl, eval_add, eval_mul,
      eval_pow, eval_sub, eval_one, eval_C, eval_X, hu, hv, mul_pow]
    ring
  · rw [← constantCoeff_apply]
    change g _ = _
    have hv₀ : g v = 1 - X := by simp [g, v]
    have hu₀ : g u = 1 + X := by simp [g, u]
    have hX : g X = 0 := by simp [g]
    simp only [map_add, map_mul, map_pow, hv₀, hu₀, hX, hn, hnr, zero_mul,
      zero_pow (show k + 2 ≠ 0 by omega), nearInitial]
    ring

end EulerianToeplitz

end

section

open Polynomial
open scoped Polynomial

namespace EulerianToeplitz

variable {K : Type*} [Field K] [CharZero K]

private theorem factorial_cast_ne_zero (k : ℕ) : (((k + 1).factorial : ℕ) : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

private theorem eval_nearInitial_poles (k : ℕ) :
    (nearInitial (K := K) k).eval 1 ≠ 0 ∧ (nearInitial (K := K) k).eval (-1) ≠ 0 := by
  have hp : (2 : K) ^ (k + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
  have he : k + 2 ≠ 0 := by omega
  constructor
  · simpa [nearInitial, zero_pow he, one_add_one_eq_two] using
      mul_ne_zero (factorial_cast_ne_zero (K := K) k) hp
  · simpa [nearInitial, zero_pow he, sub_neg_eq_add, one_add_one_eq_two] using
      mul_ne_zero (factorial_cast_ne_zero (K := K) k) hp

theorem eval_derivative_nearInitial_ne_zero (k : ℕ) {y : K}
    (hroot : (nearInitial k).IsRoot y) : (nearInitial k).derivative.eval y ≠ 0 := by
  have hf := factorial_cast_ne_zero (K := K) k
  have hk : (((k + 2 : ℕ) : K)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : 1 - y ≠ 0 := by
    intro h
    have hy : y = 1 := (sub_eq_zero.mp h).symm
    exact (eval_nearInitial_poles (K := K) k).1 (hy ▸ hroot)
  have hsum : (1 + y) ^ (k + 2) + (1 - y) ^ (k + 2) = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hf
    simpa [IsRoot, nearInitial] using hroot
  intro hderiv
  have hdiff : (1 + y) ^ (k + 1) = (1 - y) ^ (k + 1) := by
    have he : (((k + 1).factorial : ℕ) : K) * ((k + 2 : ℕ) : K) *
        ((1 + y) ^ (k + 1) - (1 - y) ^ (k + 1)) = 0 := by
      have hn : k + 2 - 1 = k + 1 := by omega
      simp [nearInitial, derivative_pow, hn, Nat.factorial_ne_zero] at hderiv
      push_cast
      linear_combination (((k + 1).factorial : ℕ) : K) * hderiv
    exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (mul_ne_zero hf hk))
  rw [pow_succ _ (k + 1), pow_succ _ (k + 1), hdiff, ← mul_add] at hsum
  apply (pow_ne_zero (k + 1) hsub)
  apply (mul_eq_zero.mp hsum).resolve_right
  have hs : (1 + y) + (1 - y) = (2 : K) := by ring
  rw [hs]
  norm_num

theorem natDegree_nearInitial (k : ℕ) (hk : Even (k + 2)) :
    (nearInitial (K := K) k).natDegree = k + 2 := by
  have hminus : (1 - X : K[X]) ^ (k + 2) = (X - 1) ^ (k + 2) := by
    rw [← hk.neg_pow (X - 1 : K[X]), neg_sub]
  have hplus : (1 + X : K[X]) = X - C (-1) := by simp [add_comm]
  have hneg : (X - 1 : K[X]) = X - C 1 := by simp
  have hmplus : ((1 + X : K[X]) ^ (k + 2)).Monic := by rw [hplus]; exact (monic_X_sub_C _).pow _
  have hmminus : ((1 - X : K[X]) ^ (k + 2)).Monic := by
    rw [hminus, hneg]
    exact (monic_X_sub_C _).pow _
  have hdplus : ((1 + X : K[X]) ^ (k + 2)).natDegree = k + 2 := by simp [hplus, natDegree_pow]
  have hdminus : ((1 - X : K[X]) ^ (k + 2)).natDegree = k + 2 := by
    simp [hminus, hneg, natDegree_pow]
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · unfold nearInitial
    refine natDegree_mul_le.trans ?_
    have hs := (natDegree_add_le _ _).trans (max_le hdplus.le hdminus.le)
    simpa only [natDegree_C, zero_add] using hs
  · have hc₁ := hmplus.coeff_natDegree
    have hc₂ := hmminus.coeff_natDegree
    rw [hdplus] at hc₁
    rw [hdminus] at hc₂
    rw [nearInitial, coeff_C_mul, coeff_add, hc₁, hc₂, one_add_one_eq_two]
    exact mul_ne_zero (factorial_cast_ne_zero k) (by norm_num)

/-- Over an algebraically closed field the near polynomial has exactly r
distinct roots, and every root is separate from both first-order poles. -/
theorem nearInitial_roots [IsAlgClosed K] (k : ℕ) (hk : Even (k + 2)) :
    (nearInitial (K := K) k).roots.card = k + 2 ∧
    (nearInitial (K := K) k).roots.Nodup ∧
    ∀ y ∈ (nearInitial (K := K) k).roots, y ≠ 1 ∧ y ≠ -1 := by
  classical
  let F : K[X] := nearInitial k
  have hF : F ≠ 0 := by
    intro h
    exact (eval_nearInitial_poles (K := K) k).1 (by simp [← show F = nearInitial k from rfl, h])
  refine ⟨(IsAlgClosed.splits F).natDegree_eq_card_roots.symm.trans (natDegree_nearInitial k hk),
    ?_, ?_⟩
  · rw [Multiset.nodup_iff_count_le_one]
    intro y
    rw [count_roots]
    by_contra! h
    have hy := (one_lt_rootMultiplicity_iff_isRoot hF).mp h
    exact eval_derivative_nearInitial_ne_zero k hy.1 hy.2
  · intro y hy
    have hroot : F.IsRoot y := isRoot_of_mem_roots hy
    exact ⟨fun h => (eval_nearInitial_poles k).1 (h ▸ hroot),
      fun h => (eval_nearInitial_poles k).2 (h ▸ hroot)⟩

end EulerianToeplitz

end
