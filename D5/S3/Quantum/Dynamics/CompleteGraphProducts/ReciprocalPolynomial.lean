/- GID: D5/S3/Quantum/Dynamics/CompleteGraphProducts/ReciprocalPolynomial
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/CompleteGraphProducts/ReciprocalPolynomial
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Monic reciprocal reduction and the shifted triple spectrum connect modular coprimality to nonvanishing. -/

import Mathlib.Algebra.Polynomial.CoeffList
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic

/-! Reciprocal polynomials of sorted complete graph triples. -/

set_option autoImplicit false

namespace D5.S3.Quantum.Dynamics.CompleteGraphProducts

open Polynomial
open scoped ComplexConjugate

def topDegree (a b c : ℕ) : ℕ := a * b * c + b * c

private def weightAt (a b c i : ℕ) : ℕ :=
  (if i = topDegree a b c then 1 else 0) +
  (if i = 0 then a else 0) +
  (if i = b * c - a * c then b else 0) +
  (if i = b * c - a * b then c else 0) +
  (if i = b * c + c then a * b else 0) +
  (if i = b * c + b then a * c else 0) +
  (if i = b * c + a then b * c else 0) +
  (if i = b * c - 1 then a * b * c else 0)

def coeffs (a b c : ℕ) : List ℕ :=
  (List.range (topDegree a b c + 1)).map (weightAt a b c)

noncomputable def numeratorNat (a b c : ℕ) : ℕ[X] := ofCoeffList (coeffs a b c)

/-- The integral numerator of the direct-product spectral sum shifted by `b*c`
for `2 ≤ a ≤ b ≤ c`. -/
noncomputable def tripleNumerator (a b c : ℕ) : ℤ[X] :=
  (numeratorNat a b c).map (Nat.castRingHom ℤ)

private theorem numeratorNat_natDegree_le (a b c : ℕ) :
    (numeratorNat a b c).natDegree ≤ topDegree a b c := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  have hn : (List.range (topDegree a b c + 1))[i]? = none := by
    apply List.getElem?_eq_none
    simp
    omega
  simp [numeratorNat, coeffs, List.getD_eq_getElem?_getD, hn]

theorem numeratorNat_natDegree_monic {a b c : ℕ} (ha : 2 ≤ a)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (numeratorNat a b c).natDegree = topDegree a b c ∧ (numeratorNat a b c).Monic := by
  have ht : c < a * b * c := by
    have hm : 2 ≤ a * b := ha.trans (Nat.le_mul_of_pos_right _ (by omega))
    calc
      c < 2 * c := by omega
      _ ≤ a * b * c := Nat.mul_le_mul_right _ hm
  have hbct : b * c < topDegree a b c := by unfold topDegree; omega
  have htop : (numeratorNat a b c).coeff (topDegree a b c) = 1 := by
    have h₁ : topDegree a b c ≠ 0 := by omega
    have h₂ : topDegree a b c ≠ b * c - a * c := by omega
    have h₃ : topDegree a b c ≠ b * c - a * b := by omega
    have h₄ : topDegree a b c ≠ b * c + c := by unfold topDegree; omega
    have h₅ : topDegree a b c ≠ b * c + b := by unfold topDegree; omega
    have h₆ : topDegree a b c ≠ b * c + a := by unfold topDegree; omega
    have h₇ : topDegree a b c ≠ b * c - 1 := by omega
    simp [numeratorNat, coeffs, List.getD_eq_getElem?_getD, weightAt, h₁, h₂, h₃, h₄, h₅, h₆, h₇]
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (numeratorNat_natDegree_le a b c)
    (by rw [htop]; exact one_ne_zero)
  exact ⟨hd, by rw [Monic, leadingCoeff, hd, htop]⟩

theorem numerator_reverse_eq {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    (numeratorNat a b c).reverse = ofCoeffList (coeffs a b c).reverse := by
  obtain ⟨hd, hm⟩ := numeratorNat_natDegree_monic ha hab hbc
  have hl : (numeratorNat a b c).coeffList = (coeffs a b c).reverse := by
    rw [coeffList_of_ne_zero hm.ne_zero, hd, coeffs, ← List.map_reverse]
    apply List.map_congr_left
    intro i hi
    have hi' : i < topDegree a b c + 1 := List.mem_range.mp (List.mem_reverse.mp hi)
    simp [numeratorNat, coeffs, List.getD_eq_getElem?_getD, List.getElem?_range hi']
  rw [← hl, ofCoeffList_coeffList]

/-- The finite certificate domain left by the strict-dominance and common-gcd tests. -/
def IsExceptionalTriple (a b c : ℕ) : Prop :=
  2 ≤ a ∧ a ≤ b ∧ b ≤ c ∧ c ≤ 59 ∧
    2 * (a * b * c) ≤ (a + 1) * (b + 1) * (c + 1) ∧ (a.gcd b).gcd c = 1



/-- The eight eigenvalue contributions of the direct product, with the
return amplitude's positive denominator omitted. -/
noncomputable def tripleLaurentNumerator (a b c : ℕ) (z : ℂ) : ℂ :=
  z ^ ((a * b * c : ℕ) : ℤ) +
  (a : ℂ) * z ^ (-((b * c : ℕ) : ℤ)) +
  (b : ℂ) * z ^ (-((a * c : ℕ) : ℤ)) +
  (c : ℂ) * z ^ (-((a * b : ℕ) : ℤ)) +
  (a : ℂ) * b * z ^ (c : ℤ) +
  (a : ℂ) * c * z ^ (b : ℤ) +
  (b : ℂ) * c * z ^ (a : ℤ) +
  (a : ℂ) * b * c * z ^ (-1 : ℤ)

theorem numeratorNat_eq_terms {a b c : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) :
    numeratorNat a b c =
      monomial (topDegree a b c) 1 +
      monomial 0 a +
      monomial (b*c - a*c) b +
      monomial (b*c - a*b) c +
      monomial (b*c + c) (a*b) +
      monomial (b*c + b) (a*c) +
      monomial (b*c + a) (b*c) +
      monomial (b*c - 1) (a*b*c) := by
  ext i
  classical
  simp only [coeff_add, coeff_monomial, numeratorNat, coeffs, coeff_ofCoeffList,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  by_cases hi : i < topDegree a b c + 1
  · simp [List.getElem?_range hi, weightAt, eq_comm]
  · have htop : topDegree a b c < i := by omega
    have hn : (List.range (topDegree a b c + 1))[i]? = none :=
      List.getElem?_eq_none (by simpa using hi)
    have hD : c ≤ a * b * c :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
    have h₂ : b * c - a * c ≠ i := by unfold topDegree at htop; omega
    have h₃ : b * c - a * b ≠ i := by unfold topDegree at htop; omega
    have h₄ : b * c + c ≠ i := by unfold topDegree at htop; omega
    have h₅ : b * c + b ≠ i := by unfold topDegree at htop; omega
    have h₆ : b * c + a ≠ i := by unfold topDegree at htop; omega
    have h₇ : b * c - 1 ≠ i := by unfold topDegree at htop; omega
    simp [hn, show 0 ≠ i by omega, htop.ne, h₂, h₃, h₄, h₅, h₆, h₇]

/-- Shifting the Laurent numerator by the least exponent `-(b*c)`
gives the integral polynomial used by the certificate. -/
theorem tripleNumerator_eval_eq_shift (a b c : ℕ) (ha : 2 ≤ a) (hab : a ≤ b) (hbc : b ≤ c)
    (z : ℂ) (hz : z ≠ 0) :
    aeval z (tripleNumerator a b c) = z ^ (b * c) * tripleLaurentNumerator a b c z := by
  have h₁ : a*c ≤ b*c := Nat.mul_le_mul_right c hab
  have h₂ : a*b ≤ b*c := Nat.mul_le_mul hab hbc
  have h₃ : 1 ≤ b*c := Nat.mul_pos (by omega) (by omega)
  have hshift (k : ℕ) : z ^ (b*c+k) = z ^ (b*c) * z ^ (k : ℤ) := by
    rw [zpow_natCast, pow_add]
  have hshiftSub (k : ℕ) (hk : k ≤ b*c) :
      z ^ (b*c-k) = z ^ (b*c) * z ^ (- (k : ℤ)) := by
    rw [← zpow_natCast z (b*c-k), Int.natCast_sub hk, sub_eq_add_neg, zpow_add₀ hz,
      zpow_natCast]
  have hunit : 1 = z ^ (b*c) * z ^ (-((b : ℤ) * c)) := by
    simpa only [Nat.sub_self, pow_zero, Nat.cast_mul] using hshiftSub (b*c) le_rfl
  rw [tripleNumerator, numeratorNat_eq_terms ha hab hbc]
  simp only [Polynomial.map_add, map_monomial, Nat.coe_castRingHom, map_add,
    aeval_monomial, algebraMap_int_eq, Int.coe_castRingHom, Int.cast_one, Int.cast_natCast, Nat.cast_mul, one_mul, pow_zero, mul_one,
    topDegree, add_comm (a*b*c) (b*c), hshift, hshiftSub (a*c) h₁, hshiftSub (a*b) h₂,
    hshiftSub 1 h₃, Nat.cast_one, tripleLaurentNumerator]
  push_cast
  linear_combination (a : ℂ) * hunit


end D5.S3.Quantum.Dynamics.CompleteGraphProducts
