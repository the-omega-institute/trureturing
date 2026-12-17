/- GID: D5/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/NumericalSemigroupPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/ciolan2021cyclotomicexponents]
   utility: none
   digest: A finite gap formula gives the numerical semigroup polynomial and its Hilbert series. -/

import Mathlib.Algebra.Group.Submonoid.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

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

/-- A numerical semigroup polynomial has constant coefficient one. -/
theorem constantCoeff_semigroupPolynomial (M : AddSubmonoid ℕ) (B : ℕ)
    (hB : ∀ n ≥ B, n ∈ M) :
    constantCoeff (semigroupPolynomial M B : ℤ⟦X⟧) = 1 := by
  rw [coe_semigroupPolynomial M B hB]
  rw [map_mul, map_sub, map_one, constantCoeff_X, sub_zero, one_mul,
    ← coeff_zero_eq_constantCoeff_apply]
  simp [hilbert, M.zero_mem]

/-- The value at one is independent of the gaps. -/
theorem eval_one_semigroupPolynomial (M : AddSubmonoid ℕ) (B : ℕ) :
    Polynomial.eval 1 (semigroupPolynomial M B) = 1 := by
  simp [semigroupPolynomial]

/-- A finite product of integral cyclotomic polynomials with positive multiplicities. -/
def IsCyclotomic (p : Polynomial ℤ) : Prop :=
  ∃ (D : Finset ℕ) (m : ℕ → ℕ), (∀ d ∈ D, 0 < d ∧ 0 < m d) ∧
    p = ∏ d ∈ D, Polynomial.cyclotomic d ℤ ^ m d

end D5.S3.Arith.NumericalSemigroups.NumericalSemigroupPolynomial
