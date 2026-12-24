/- GID: D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite gap formula gives the numerical semigroup polynomial and its Hilbert series. -/

import D5.S1.Recurrence.Witt.PrimitiveEulerLedger
import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# Numerical semigroup polynomials

The finite gap formula gives the semigroup polynomial and relates it to the Hilbert series.
-/

noncomputable section

namespace D5.S3.Arith.NumericalSemigroups.NumericalSemigroupPolynomial

open Finset PowerSeries

/-- The Hilbert series has coefficient one at each member of the semigroup. -/
def hilbert (M : AddSubmonoid ℕ) : ℤ⟦X⟧ := by
  classical
  exact PowerSeries.mk fun n => if n ∈ M then 1 else 0

/-- The finite gap formula for the semigroup polynomial, with a conductor bound B. -/
def semigroupPolynomial (M : AddSubmonoid ℕ) (B : ℕ) : Polynomial ℤ := by
  classical
  exact 1 + (Polynomial.X - 1) *
    ∑ n ∈ (range B).filter (fun n => n ∉ M), Polynomial.X ^ n

/-- The finite gap polynomial multiplies the Hilbert series by one minus X. -/
theorem coe_semigroupPolynomial (M : AddSubmonoid ℕ) (B : ℕ)
    (hB : ∀ n ≥ B, n ∈ M) :
    (semigroupPolynomial M B : ℤ⟦X⟧) = (1 - X) * hilbert M := by
  classical
  let gaps : ℤ⟦X⟧ := ∑ n ∈ (range B).filter (fun n => n ∉ M), X ^ n
  have h : hilbert M = PowerSeries.mk 1 - gaps := by
    ext n
    simp only [hilbert, coeff_mk, map_sub, Pi.one_apply, gaps, map_sum, coeff_X_pow]
    by_cases hn : n ∈ M
    · simp [hn]
    · have hb : n < B := lt_of_not_ge (fun hle => hn (hB n hle))
      simp [hn, hb]
  rw [h, mul_sub, mul_comm (1 - X), mk_one_mul_one_sub_eq_one]
  rw [← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [semigroupPolynomial, map_add, map_mul, map_one, map_sub, map_sum, map_pow,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  change 1 + (X - 1) * gaps = 1 - (1 - X) * gaps
  ring

/-- The finite gap polynomial has constant coefficient one for every cutoff. -/
theorem constantCoeff_semigroupPolynomial (M : AddSubmonoid ℕ) (B : ℕ) :
    constantCoeff (semigroupPolynomial M B : ℤ⟦X⟧) = 1 := by
  classical
  have hgap : ∀ n ∈ (range B).filter (fun n => n ∉ M), n ≠ 0 := by
    intro n hn he
    subst n
    exact (mem_filter.mp hn).2 M.zero_mem
  rw [← Polynomial.coeToPowerSeries.ringHom_apply]
  simp only [semigroupPolynomial, map_add, map_mul, map_one, map_sub, map_sum, map_pow,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, constantCoeff_X]
  have hs : ∑ n ∈ (range B).filter (fun n => n ∉ M), (0 : ℤ) ^ n = 0 :=
    sum_eq_zero fun n hn => zero_pow (hgap n hn)
  rw [hs, mul_zero, add_zero]

/-- The value at one is independent of the gaps. -/
theorem eval_one_semigroupPolynomial (M : AddSubmonoid ℕ) (B : ℕ) :
    Polynomial.eval 1 (semigroupPolynomial M B) = 1 := by
  simp [semigroupPolynomial]

/-- A finite product of integral cyclotomic polynomials with positive multiplicities. -/
def IsCyclotomic (p : Polynomial ℤ) : Prop :=
  ∃ (D : Finset ℕ) (m : ℕ → ℕ), (∀ d ∈ D, 0 < d ∧ 0 < m d) ∧
    p = ∏ d ∈ D, Polynomial.cyclotomic d ℤ ^ m d

open D5.S1.Recurrence.Witt.PrimitiveEulerLedger

private theorem factor_eq_expand_binomial (n : ℕ) (hn : n ≠ 0) (c : ℤ) :
    eulerFactor n c = expand n hn (rescale (-1) (binomialSeries ℤ (-c))) := by
  ext k
  simp [coeff_eulerFactor, coeff_expand, coeff_rescale, binomialSeries_coeff]

private theorem factor_index_zero (c : ℤ) : eulerFactor 0 c = 1 := by
  ext j
  simp

/-- Adding ledger exponents multiplies their Euler factors. -/
theorem factor_add (n : ℕ) (a b : ℤ) :
    eulerFactor n (a + b) = eulerFactor n a * eulerFactor n b := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [factor_index_zero]
  · simp only [factor_eq_expand_binomial n hn, neg_add, binomialSeries_add, map_mul]

/-- A nonpositive ledger entry gives an ordinary polynomial factor. -/
theorem factor_neg_nat (n : ℕ) (hn : n ≠ 0) (a : ℕ) :
    eulerFactor n (- (a : ℤ)) = (1 - X ^ n) ^ a := by
  simp [factor_eq_expand_binomial n hn, binomialSeries_nat, rescale_X, sub_eq_add_neg]

/-- A zero ledger entry has unit Euler factor. -/
theorem factor_zero (n : ℕ) : eulerFactor n 0 = 1 := by
  obtain rfl | hn := eq_or_ne n 0
  · exact factor_index_zero 0
  · simpa using factor_neg_nat n hn 0

/-- Substitution by a positive power multiplies the factor index. -/
theorem expand_factor (k n : ℕ) (hk : k ≠ 0) (c : ℤ) :
    expand k hk (eulerFactor n c) = eulerFactor (k * n) c := by
  obtain rfl | hn := eq_or_ne n 0
  · simp [factor_index_zero]
  · rw [factor_eq_expand_binomial n hn, factor_eq_expand_binomial (k * n) (mul_ne_zero hk hn),
      expand_mul _ _ n hn]

end D5.S3.Arith.NumericalSemigroups.NumericalSemigroupPolynomial
