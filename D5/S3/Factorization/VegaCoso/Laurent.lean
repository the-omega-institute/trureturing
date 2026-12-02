/- GID: D5/S3/Factorization/VegaCoso/Laurent
   generality: G
   mirror-B: D5/B/S3/Factorization/VegaCoso/Laurent
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Transfer coefficient feasibility from ordinary to integral Laurent polynomials. -/

import D5.S3.Factorization.VegaCoso.Threshold
import Mathlib.Algebra.Polynomial.Laurent

namespace VegaCoso

open Polynomial
open LaurentPolynomial (T)

noncomputable section

abbrev IntegralLaurent := LaurentPolynomial ℤ

def LaurentNonneg (p : IntegralLaurent) : Prop := ∀ t, 0 ≤ p.coeff t

def shift (a : ℤ) (p : ℤ[X]) : IntegralLaurent := p.toLaurent * T a

@[simp] theorem coeff_shift (a : ℤ) (p : ℤ[X]) (j : ℤ) :
    (shift a p).coeff j = p.toLaurent.coeff (j - a) := by
  rw [shift, LaurentPolynomial.T, AddMonoidAlgebra.coeff_mul_single_apply, mul_one, sub_eq_add_neg]

@[simp] theorem coeff_toLaurent_nat (p : ℤ[X]) (j : ℕ) :
    p.toLaurent.coeff (j : ℤ) = p.coeff j :=
  Finsupp.mapDomain_apply_of_injective Nat.cast_injective p.toFinsupp.coeff j

theorem coeff_toLaurent_neg (p : ℤ[X]) {a : ℤ} (ha : a < 0) :
    p.toLaurent.coeff a = 0 := by
  rw [LaurentPolynomial.coeff_toLaurent]
  exact Finsupp.mapDomain_of_notMem_range _ _ (by
    rintro ⟨j, rfl⟩
    change (j : ℤ) < 0 at ha
    omega)

theorem shift_nonneg_iff (a : ℤ) (p : ℤ[X]) : LaurentNonneg (shift a p) ↔ Nonneg p := by
  constructor
  · intro h j
    simpa only [coeff_shift, add_sub_cancel_right, coeff_toLaurent_nat] using h ((j : ℤ) + a)
  · intro h j
    rw [coeff_shift]
    by_cases hj : j - a < 0
    · rw [coeff_toLaurent_neg p hj]
    · obtain ⟨i, hi⟩ : ∃ i : ℕ, (i : ℤ) = j - a := ⟨(j - a).toNat, by omega⟩
      rw [← hi, coeff_toLaurent_nat]
      exact h i

def symmetricBase (n : ℕ) : IntegralLaurent := shift (-1) (base n)

def signedFactor : IntegralLaurent := shift (-1) quadratic

theorem shift_mul (a b : ℤ) (p q : ℤ[X]) :
    shift a p * shift b q = shift (a + b) (p * q) := by
  rw [shift, shift, shift, map_mul, LaurentPolynomial.T_add]
  ac_rfl

theorem symmetricBase_pow (n k : ℕ) : symmetricBase n ^ k = shift (-(k : ℤ)) (base n ^ k) := by
  induction k with
  | zero => simp [shift]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, symmetricBase, shift_mul]
    congr 1
    omega

theorem symmetricBase_pow_mul_signedFactor (n k : ℕ) :
    symmetricBase n ^ k * signedFactor = shift (-(k : ℤ) - 1) (base n ^ k * quadratic) := by
  rw [symmetricBase_pow, signedFactor, shift_mul, sub_eq_add_neg]

/-- Exact correspondence between the Laurent feasibility condition and the shifted numerator. -/
theorem laurent_feasible_iff (n k : ℕ) :
    LaurentNonneg (symmetricBase n ^ k * signedFactor) ↔ Nonneg (base n ^ k * quadratic) := by
  rw [symmetricBase_pow_mul_signedFactor, shift_nonneg_iff]

end

end VegaCoso
