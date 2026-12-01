/- GID: D5/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity
   generality: I
   mirror-B: D5/B/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The shifted A248667 numerator has primitive coefficients exactly at indices with permitted prime divisors. -/

import D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization
import D5.S1.Recurrence.Invariants.SelfReferentialQuotientFirstOccurrence
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Tactic.LinearCombination

namespace D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity

open Polynomial
open D5.S3.Arith.PolynomialValues.KurkovA248667CompositeFactorization
  (Q Q_coeff Q_map primitive_iff_no_prime C_dvd_iff_zmod)
open D5.S1.Recurrence.Invariants.SelfReferentialQuotientFirstOccurrence (T)

/-- Substitute the affine argument `nx+r` in the unit-slope numerator recurrence. -/
noncomputable def shiftedNumerator (n : ℕ) (r : ℤ) : ℤ[X] :=
  (Q (1 : ℤ) (n - 1)).comp (C (n : ℤ) * X + C r)

private theorem eval_Q_succ {R : Type*} [CommRing R] (r : R) (m : ℕ) :
    (Q (1 : R) (m + 1)).eval r =
      (r + ((m : R) + 1)) * (Q (1 : R) m).eval r + 1 := by
  simp [Q]

/-- After a zero multiplier at index b, the evaluated recurrence starts again at one. -/
private theorem eval_Q_after_reset {R : Type*} [CommRing R] (r : R) (b : ℕ)
    (hb : r + (b : R) = 0) (j : ℕ) :
    (Q (1 : R) (b + j)).eval r = (T j : R) := by
  induction j with
  | zero =>
      simp only [Nat.add_zero, T, Nat.cast_one]
      cases b with
      | zero => simp [Q]
      | succ m =>
          rw [eval_Q_succ]
          have hz : r + ((m : R) + 1) = 0 := by simpa using hb
          simp [hz]
  | succ j ih =>
      rw [show b + (j + 1) = b + j + 1 by omega, eval_Q_succ, ih, T]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul]
      have hstep : r + ((b : R) + (j : R) + 1) = (j : R) + 1 := by
        linear_combination hb
      rw [hstep]

/-- For every positive divisor, reduction of the whole polynomial is a constant.
The phase is the nonnegative Euclidean remainder, even for negative shifts. -/
theorem shiftedNumerator_map_eq_C (n d : ℕ) (hn : 0 < n) (hd : 0 < d)
    (hdn : d ∣ n) (r : ℤ) :
    (shiftedNumerator n r).map (Int.castRingHom (ZMod d)) =
      C (T (((r - 1) % (d : ℤ)).toNat) : ZMod d) := by
  let s := ((r - 1) % (d : ℤ)).toNat
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  have hs0 : 0 ≤ (r - 1) % (d : ℤ) := Int.emod_nonneg _ (ne_of_gt hdZ)
  have hs1 : (r - 1) % (d : ℤ) < (d : ℤ) := Int.emod_lt_of_pos _ hdZ
  have hsZ : (s : ℤ) = (r - 1) % (d : ℤ) := Int.toNat_of_nonneg hs0
  have hs : s < d := by exact_mod_cast (hsZ.trans_lt hs1)
  let b := n - 1 - s
  have hle := Nat.le_of_dvd hn hdn
  have hidx : b + s + 1 = n := by dsimp [b]; omega
  have hnzero : (n : ZMod d) = 0 := (ZMod.natCast_eq_zero_iff n d).mpr hdn
  have hscast : (s : ZMod d) = (r : ZMod d) - 1 := by
    rw [← Int.cast_natCast, hsZ, ZMod.intCast_mod, Int.cast_sub, Int.cast_one]
  have hcast : (b : ZMod d) + (s : ZMod d) + 1 = (n : ZMod d) := by
    simpa only [Nat.cast_add, Nat.cast_one] using
      congrArg (fun k : ℕ => (k : ZMod d)) hidx
  have hb : (r : ZMod d) + (b : ZMod d) = 0 := by
    linear_combination hcast - hscast + hnzero
  have hidx' : n - 1 = b + s := by omega
  rw [shiftedNumerator, map_comp, Q_map]
  simp only [map_one, Polynomial.map_add, Polynomial.map_mul, map_C, map_X,
    Int.coe_castRingHom, Int.cast_natCast, hnzero, C_0, zero_mul, zero_add, comp_C]
  rw [hidx', eval_Q_after_reset (r : ZMod d) b hb s]

private theorem shiftedNumerator_leadingCoeff (n : ℕ) (hn : 0 < n) (r : ℤ) :
    (shiftedNumerator n r).leadingCoeff = (n : ℤ) ^ (n - 1) := by
  have hnz : (n : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hc := Q_coeff (1 : ℤ) (n - 1)
  have hdeg : (Q (1 : ℤ) (n - 1)).natDegree = n - 1 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
      ((natDegree_le_iff_coeff_eq_zero).mpr hc.1)
    simp [hc.2]
  have hlc : (Q (1 : ℤ) (n - 1)).leadingCoeff = 1 := by
    rw [leadingCoeff, hdeg, hc.2, one_pow]
  have hlinear : (C (n : ℤ) * X + C r).natDegree ≠ 0 := by
    rw [natDegree_linear hnz]
    decide
  rw [shiftedNumerator, leadingCoeff_comp hlinear, hlc, hdeg, leadingCoeff_linear hnz, one_mul]

/-- The primitive indices are characterized solely by the scalar residues at their prime divisors. -/
theorem shiftedNumerator_isPrimitive_iff (n : ℕ) (hn : 0 < n) (r : ℤ) :
    (shiftedNumerator n r).IsPrimitive ↔
      ∀ p : ℕ, Nat.Prime p → p ∣ n →
        (T (((r - 1) % (p : ℤ)).toNat) : ZMod p) ≠ 0 := by
  rw [primitive_iff_no_prime]
  constructor
  · intro h p hp hpn hz
    apply h p hp
    rw [C_dvd_iff_zmod, shiftedNumerator_map_eq_C n p hn hp.pos hpn r, hz, C_0]
  · intro h p hp hc
    have hpow := (C_dvd_iff_dvd_coeff (p : ℤ) (shiftedNumerator n r)).mp hc
      (shiftedNumerator n r).natDegree
    rw [coeff_natDegree, shiftedNumerator_leadingCoeff n hn r] at hpow
    have hpn : p ∣ n := Int.natCast_dvd_natCast.mp
      ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpow)
    rw [C_dvd_iff_zmod, shiftedNumerator_map_eq_C n p hn hp.pos hpn r, C_eq_zero] at hc
    exact h p hp hpn hc

/-- Primitive positive indices for a fixed shift are closed under positive divisors. -/
theorem shiftedNumerator_divisor_closed (n d : ℕ) (r : ℤ) (hn : 0 < n)
    (hd : 0 < d) (hdn : d ∣ n) :
    (shiftedNumerator n r).IsPrimitive → (shiftedNumerator d r).IsPrimitive := by
  rw [shiftedNumerator_isPrimitive_iff n hn r, shiftedNumerator_isPrimitive_iff d hd r]
  intro h p hp hpd
  exact h p hp (dvd_trans hpd hdn)

/-- Primitive positive indices for a fixed shift are closed under multiplication. -/
theorem shiftedNumerator_mul_closed (n m : ℕ) (r : ℤ) (hn : 0 < n) (hm : 0 < m) :
    (shiftedNumerator n r).IsPrimitive → (shiftedNumerator m r).IsPrimitive →
      (shiftedNumerator (n * m) r).IsPrimitive := by
  rw [shiftedNumerator_isPrimitive_iff n hn r, shiftedNumerator_isPrimitive_iff m hm r,
    shiftedNumerator_isPrimitive_iff (n * m) (Nat.mul_pos hn hm) r]
  intro h₁ h₂ p hp hprod
  rcases hp.dvd_mul.mp hprod with h | h
  · exact h₁ p hp h
  · exact h₂ p hp h

#print axioms shiftedNumerator_map_eq_C
#print axioms shiftedNumerator_isPrimitive_iff
#print axioms shiftedNumerator_divisor_closed
#print axioms shiftedNumerator_mul_closed

end D5.S3.Arith.PolynomialValues.A248667ShiftedPrimitivity
