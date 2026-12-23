/- GID: D5/S3/Analytic/Fourier/CauchyCompound/BesselReflectedCoefficients
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyCompound/BesselReflectedCoefficients
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.NumberTheory.BernoulliPolynomials, mathlib/module/Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities]
   utility: none
   digest: Reflection makes the signed square-product coefficients divisible by the Bessel normalization factor. -/

import Mathlib.NumberTheory.BernoulliPolynomials
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# Polynomial normalization of reflected square-product coefficients

The positive-order coefficients in the product of the two elementary symmetric
series vanish on the line v = −u−1. Division by the corresponding monic linear
factor gives the normalization needed by the fixed-order Legendre hard-edge
correction.
-/

noncomputable section

open Finset Polynomial
open scoped PowerSeries

namespace D5.S3.Analytic.Fourier.CauchyCompound.BesselReflectedCoefficients

private def powerSum (j : ℕ) : ℚ[X] :=
  C ((2 * (j + 1) + 1 : ℚ)⁻¹) * (Polynomial.bernoulli (2 * (j + 1) + 1)).comp (X + 1)

private def reflect : ℚ[X] →+* ℚ[X] :=
  Polynomial.eval₂RingHom C (-X - 1)

private lemma eval_powerSum (j u : ℕ) :
    (powerSum j).eval (u : ℚ) = ∑ i : Fin u, ((i.val + 1 : ℚ) ^ 2) ^ (j + 1) := by
  have hodd : Odd (2 * (j + 1) + 1) := ⟨j + 1, by omega⟩
  have h := Polynomial.sum_range_pow_eq_bernoulli_sub (u + 1) (2 * (j + 1))
  rw [bernoulli_eq_zero_of_odd hodd (by omega), sub_zero, Finset.sum_range_succ'] at h
  simp only [Nat.cast_succ, Nat.cast_zero, zero_pow (by omega : 2 * (j + 1) ≠ 0),
    add_zero] at h
  simp only [powerSum, eval_mul, eval_C, eval_comp, eval_add, eval_X, eval_one,
    ← pow_mul]
  push_cast at h
  rw [← h, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
  exact (Fin.sum_univ_eq_sum_range (fun i : ℕ => (i + 1 : ℚ) ^ (2 * (j + 1))) u).symm

private lemma reflect_powerSum (j : ℕ) : reflect (powerSum j) = -powerSum j := by
  have hodd : Odd (2 * (j + 1) + 1) := ⟨j + 1, by omega⟩
  have h := congrArg (fun p : ℚ[X] => p.comp (X + 1))
    (Polynomial.bernoulli_comp_one_sub_X (2 * (j + 1) + 1))
  simp only [comp_assoc, sub_comp, one_comp, X_comp, neg_comp,
    hodd.neg_one_pow, neg_one_mul] at h
  have harg : 1 - (X + 1 : ℚ[X]) = -X := by ring
  rw [harg] at h
  have hc : (-X - 1 : ℚ[X]) + 1 = -X := sub_add_cancel _ _
  change (powerSum j).comp (-X - 1) = -powerSum j
  rw [powerSum, mul_comp, C_comp, comp_assoc, add_comp, X_comp, one_comp, hc, h, mul_neg]

private def signedPowerSum (j : ℕ) : ℚ[X] :=
  (-1) ^ j * powerSum j

/-- The Newton recurrence for the elementary symmetric coefficient polynomials. -/
def elementary : ℕ → ℚ[X]
  | 0 => 1
  | n + 1 => C ((n + 1 : ℚ)⁻¹) *
      ∑ a ∈ (antidiagonal n).attach, elementary a.val.1 * signedPowerSum a.val.2
termination_by n => n
decreasing_by
  have h := Finset.mem_antidiagonal.mp a.property
  omega

private lemma elementary_succ (n : ℕ) :
    elementary (n + 1) = C ((n + 1 : ℚ)⁻¹) *
      ∑ a ∈ antidiagonal n, elementary a.1 * signedPowerSum a.2 := by
  rw [elementary]
  congr 1
  exact Finset.sum_attach (antidiagonal n) (fun a => elementary a.1 * signedPowerSum a.2)

private lemma eval_elementary (u n : ℕ) :
    (elementary n).eval (u : ℚ) =
      MvPolynomial.eval (fun i : Fin u => (i.val + 1 : ℚ) ^ 2)
        (MvPolynomial.esymm (Fin u) ℚ n) := by
  let x (i : Fin u) : ℚ := (i.val + 1 : ℚ) ^ 2
  change (elementary n).eval (u : ℚ) = MvPolynomial.eval x _
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [elementary, MvPolynomial.esymm_zero]
    | succ n =>
      have h := congrArg (MvPolynomial.eval x)
        (MvPolynomial.mul_esymm_eq_sum (Fin u) ℚ (n + 1))
      simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum, MvPolynomial.psum,
        MvPolynomial.eval_X] at h
      rw [elementary_succ, eval_mul, eval_C, eval_finsetSum]
      apply (inv_mul_eq_iff_eq_mul₀ (by positivity : (n + 1 : ℚ) ≠ 0)).mpr
      push_cast at h
      rw [h, Finset.mul_sum]
      let e : ℕ × ℕ ↪ ℕ × ℕ :=
        (Function.Embedding.refl ℕ).prodMap ⟨Nat.succ, Nat.succ_injective⟩
      have hf : (antidiagonal (n + 1)).filter (fun a => a.1 < n + 1) =
          (antidiagonal n).map e := by
        rw [Finset.Nat.antidiagonal_succ']
        change (Finset.cons (n + 1, 0) ((antidiagonal n).map e) _).filter _ = _
        rw [Finset.filter_cons_of_neg (fun a : ℕ × ℕ => a.1 < n + 1) _ _ _
          (Nat.lt_irrefl (n + 1)), Finset.filter_map]
        congr 1
        exact Finset.filter_true_of_mem fun a ha => by
          have hs := Finset.mem_antidiagonal.mp ha
          change a.1 < n + 1
          omega
      rw [hf]
      · rw [Finset.sum_map]
        apply Finset.sum_congr rfl
        intro a ha
        have hs := Finset.mem_antidiagonal.mp ha
        have hsign : (-1 : ℚ) ^ (n + 1 + 1) * (-1) ^ a.1 = (-1) ^ a.2 := by
          rw [← pow_add, show n + 1 + 1 + a.1 = a.2 + 2 * (a.1 + 1) by omega,
            pow_add, pow_mul]
          norm_num
        change (elementary a.1 * signedPowerSum a.2).eval (u : ℚ) =
          (-1 : ℚ) ^ (n + 1 + 1) * ((-1) ^ a.1 *
            MvPolynomial.eval x (MvPolynomial.esymm (Fin u) ℚ a.1) *
              ∑ i, x i ^ (a.2 + 1))
        simp only [eval_mul, signedPowerSum, eval_pow, eval_neg, eval_one]
        rw [ih a.1 (by omega), eval_powerSum]
        dsimp only [x]
        rw [← hsign]
        ring

private def elementarySeries : PowerSeries ℚ[X] :=
  PowerSeries.mk elementary

private def logarithmicDerivative : PowerSeries ℚ[X] :=
  PowerSeries.mk signedPowerSum

private lemma derivative_elementarySeries :
    PowerSeries.derivative elementarySeries = elementarySeries * logarithmicDerivative := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul]
  simp only [elementarySeries, logarithmicDerivative, PowerSeries.coeff_mk, elementary_succ]
  have h : (n + 1 : ℚ[X]) = C (n + 1 : ℚ) := by simp
  rw [h, mul_right_comm, ← map_mul, inv_mul_cancel₀ (by positivity), map_one, one_mul]

private lemma map_derivative (f : ℚ[X] →+* ℚ[X]) (s : PowerSeries ℚ[X]) :
    PowerSeries.map f (PowerSeries.derivative s) =
      PowerSeries.derivative (PowerSeries.map f s) := by
  apply PowerSeries.ext
  intro n
  simp [PowerSeries.coeff_derivative]

private lemma reflect_logarithmicDerivative :
    PowerSeries.map reflect logarithmicDerivative = -logarithmicDerivative := by
  apply PowerSeries.ext
  intro n
  simp [logarithmicDerivative, signedPowerSum, reflect_powerSum]

private lemma elementarySeries_mul_reflect :
    elementarySeries * PowerSeries.map reflect elementarySeries = 1 := by
  let s := elementarySeries * PowerSeries.map reflect elementarySeries
  have hd : PowerSeries.derivative s = 0 := by
    dsimp only [s]
    let : Algebra ℚ[X] (PowerSeries ℚ[X]) := MvPowerSeries.instAlgebra
    rw [Derivation.leibniz, ← map_derivative, derivative_elementarySeries, map_mul,
      reflect_logarithmicDerivative]
    simp only [smul_eq_mul]
    ring
  change s = 1
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    dsimp only [s]
    rw [PowerSeries.coeff_mul]
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, PowerSeries.coeff_map,
      elementarySeries, PowerSeries.coeff_mk, elementary, map_one, mul_one,
      PowerSeries.coeff_one, ite_true]
  | succ n =>
    have h := congrArg (PowerSeries.coeff n) hd
    rw [PowerSeries.coeff_derivative, map_zero] at h
    rw [(mul_eq_zero.mp h).resolve_right (by exact_mod_cast n.succ_ne_zero)]
    simp

/-- The coefficient of order r in the product of the two polynomial series. -/
def numerator (r : ℕ) : (ℚ[X])[X] :=
  ∑ a ∈ antidiagonal r, C (elementary a.1) * (elementary a.2).map C

private lemma eval_reflected_numerator (r : ℕ) (hr : 0 < r) :
    (numerator r).eval (-X - 1) = 0 := by
  have h := congrArg (PowerSeries.coeff r) elementarySeries_mul_reflect
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_one, ite_eq_right hr.ne'] at h
  simpa [numerator, eval_finsetSum, elementarySeries, reflect, eval_map] using h

/-- The signed monic quotient by v + u + 1, as a polynomial in v over ℚ[u]. -/
def normalizedCorrection (r : ℕ) : (ℚ[X])[X] :=
  C ((-1) ^ r) * ((numerator r) /ₘ (X - C (-X - 1)))

private lemma mul_normalizedCorrection (r : ℕ) (hr : 0 < r) :
    (X - C (-X - 1)) * normalizedCorrection r = C ((-1) ^ r) * numerator r := by
  have hm := monic_X_sub_C (-X - 1 : ℚ[X])
  have hd : X - C (-X - 1) ∣ numerator r :=
    dvd_iff_isRoot.mpr (eval_reflected_numerator r hr)
  have h := modByMonic_add_div (numerator r) (X - C (-X - 1))
  rw [(modByMonic_eq_zero_iff_dvd hm).mpr hd, zero_add] at h
  rw [normalizedCorrection, mul_left_comm, h]

/-- The generating polynomial for the elementary symmetric functions of the first u squares. -/
def squareProduct (u : ℕ) : ℚ[X] :=
  ∏ i : Fin u, (C ((i.val + 1 : ℚ) ^ 2) * X + 1)

private lemma coeff_squareProduct (u n : ℕ) :
    (squareProduct u).coeff n = (elementary n).eval (u : ℚ) := by
  classical
  rw [eval_elementary, squareProduct, Fintype.prod_add, finsetSum_coeff]
  simp only [prod_const_one, mul_one, Finset.prod_mul_distrib, ← map_prod, prod_const,
    coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  simp_rw [eq_comm (a := n) (b := Finset.card _)]
  have hp : (Finset.univ : Finset (Fin u)).powerset = Finset.univ := by
    ext a
    simp
  rw [← hp, ← Finset.powersetCard_eq_filter]
  simp [MvPolynomial.esymm]

/-- Evaluation at the two nonnegative integer lengths used in the source pairing. -/
def correctionAt (r : ℕ) (uv : ℕ × ℕ) : ℚ :=
  ((normalizedCorrection r).eval (C (uv.2 : ℚ))).eval (uv.1 : ℚ)

private lemma eval_numerator (r u v : ℕ) :
    ((numerator r).eval (C (v : ℚ))).eval (u : ℚ) =
      (squareProduct u * squareProduct v).coeff r := by
  rw [numerator, Polynomial.coeff_mul]
  simp only [eval_finsetSum, eval_mul, eval_C, eval_map, eval₂_at_apply, coeff_squareProduct]

/-- For every positive order, the reflected polynomial quotient equals the signed coefficient
of the product of both square lists, divided by the exact pairing denominator. -/
theorem correctionAt_eq_signed_coefficient (r : ℕ) (uv : ℕ × ℕ) (hr : 0 < r) :
    correctionAt r uv =
      (-1 : ℚ) ^ r * (squareProduct uv.1 * squareProduct uv.2).coeff r /
        ((uv.1 : ℚ) + uv.2 + 1) := by
  have h := congrArg (fun p : (ℚ[X])[X] => (p.eval (C (uv.2 : ℚ))).eval (uv.1 : ℚ))
    (mul_normalizedCorrection r hr)
  simp only [eval_mul, eval_sub, eval_X, eval_C, eval_neg, eval_one, eval_pow, eval_numerator] at h
  apply (eq_div_iff (by positivity)).mpr
  unfold correctionAt
  linear_combination h

end D5.S3.Analytic.Fourier.CauchyCompound.BesselReflectedCoefficients
