/- GID: D5/S1/Recurrence/Invariants/FactorialSumCongruences
   generality: G
   mirror-B: D5/B/S1/Recurrence/Invariants/FactorialSumCongruences
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Data.Nat.Factorial.BigOperators]
   utility: none
   digest: Periodic residues, divisibility closure, and alternating factorial sums for A000522. -/

import D5.S1.Recurrence.Invariants.SelfReferentialQuotientFirstOccurrence
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Congruences and divisibility for A000522

The recurrence has periodic residues. The resulting transport of divisibility
gives the closure properties of OEIS A064383. Expanding the recurrence in falling
factorials gives the alternating sum of Sondow and Schalm, Lemma 5.2
(arXiv:0709.0671v3), and the criterion for OEIS A064384.
-/

namespace D5.S1.Recurrence.Invariants.FactorialSumCongruences

open SelfReferentialQuotientFirstOccurrence (T)
open scoped BigOperators

private theorem t_shift_mul_modEq (d q m : ℕ) : T (d * q + m) ≡ T m [MOD d] := by
  induction m with
  | zero =>
      have hdq : d * q ≡ 0 [MOD d] := (dvd_mul_right d q).modEq_zero_nat
      rw [Nat.add_zero]
      cases h : d * q with
      | zero => exact Nat.ModEq.refl _
      | succ s =>
          have hs : s + 1 ≡ 0 [MOD d] := h ▸ hdq
          simpa only [T, zero_mul, zero_add] using (hs.mul_right (T s)).add_right 1
  | succ m ih =>
      have hi : d * q + (m + 1) ≡ m + 1 [MOD d] :=
        Nat.modulus_mul_add_modEq_iff.mpr (Nat.ModEq.refl _)
      rw [← Nat.add_assoc, T, T]
      exact (hi.mul ih).add_right 1

/-- Adding the modulus to the index preserves the residue of A000522. -/
theorem t_periodic (m d : ℕ) : T (m + d) ≡ T m [MOD d] := by
  simpa only [Nat.mul_one, Nat.add_comm d m] using t_shift_mul_modEq d 1 m

private theorem t_dvd_transport {d n : ℕ} (hn : 0 < n) (hdn : d ∣ n) :
    d ∣ T (n - 1) ↔ d ∣ T (d - 1) := by
  have hd := Nat.pos_of_dvd_of_pos hdn hn
  obtain ⟨q, rfl⟩ := hdn
  cases q with
  | zero => simp at hn
  | succ q =>
      rw [show d * (q + 1) - 1 = d * q + (d - 1) by rw [Nat.mul_succ]; omega]
      exact (t_shift_mul_modEq d q (d - 1)).dvd_iff (dvd_refl d)

/-- Positive divisors inherit the divisibility condition defining A064383. -/
theorem t_divisor_closure {n d : ℕ} (hn : 0 < n) (hdn : d ∣ n)
    (h : n ∣ T (n - 1)) : d ∣ T (d - 1) :=
  (t_dvd_transport hn hdn).mp (dvd_trans hdn h)

/-- Coprime positive indices satisfying the divisibility condition are closed under product. -/
theorem t_coprime_product_closure {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hA : a ∣ T (a - 1)) (hB : b ∣ T (b - 1)) :
    a * b ∣ T (a * b - 1) := by
  have hab := Nat.mul_pos ha hb
  exact hcop.mul_dvd_of_dvd_of_dvd
    ((t_dvd_transport hab (dvd_mul_right a b)).mpr hA)
    ((t_dvd_transport hab (dvd_mul_left b a)).mpr hB)

private theorem t_eq_sum_descFactorial (m : ℕ) :
    T m = ∑ k ∈ Finset.range (m + 1), m.descFactorial k := by
  induction m with
  | zero => simp [T]
  | succ m ih =>
      rw [T, ih, Finset.sum_range_succ' (m + 1).descFactorial (m + 1),
        Nat.descFactorial_zero, Finset.mul_sum]
      simp only [Nat.succ_descFactorial_succ]

/-- The alternating sum of factorials from index zero through `n - 1`. -/
def alternatingFactorialSum (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (k.factorial : ℤ)

/-- At every positive modulus, the preceding term of A000522 is the alternating factorial residue. -/
theorem t_modEq_alternating_factorial {n : ℕ} (hn : 0 < n) :
    (T (n - 1) : ℤ) ≡ alternatingFactorialSum n [ZMOD (n : ℤ)] := by
  apply (ZMod.intCast_eq_intCast_iff _ _ n).mp
  have hsize : n - 1 + 1 = n := by omega
  rw [alternatingFactorialSum, Int.cast_natCast, t_eq_sum_descFactorial, hsize,
    Nat.cast_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, Int.cast_natCast, Nat.factorial_eq_prod_range_add_one,
    Nat.cast_prod, ← show (∏ _i ∈ Finset.range k, (-1 : ZMod n)) = (-1) ^ k by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hk' := Finset.mem_range.mp hk
  rw [Nat.cast_sub (show i ≤ n - 1 by omega), Nat.cast_sub (show 1 ≤ n by omega),
    Nat.cast_add, Nat.cast_one, ZMod.natCast_self]
  ring

/-- The prime set A064384, defined by divisibility of the alternating factorial sum. -/
def a064384 : Set ℕ := {p | p.Prime ∧ (p : ℤ) ∣ alternatingFactorialSum p}

/-- A prime belongs to A064384 exactly when it divides the preceding term of A000522. -/
theorem mem_a064384_iff {p : ℕ} (hp : p.Prime) : p ∈ a064384 ↔ p ∣ T (p - 1) := by
  have h := (ZMod.intCast_eq_intCast_iff _ _ p).mpr (t_modEq_alternating_factorial hp.pos)
  rw [Int.cast_natCast] at h
  change p.Prime ∧ (p : ℤ) ∣ alternatingFactorialSum p ↔ p ∣ T (p - 1)
  rw [and_iff_right hp, ← ZMod.intCast_zmod_eq_zero_iff_dvd, ← h, ZMod.natCast_eq_zero_iff]

end D5.S1.Recurrence.Invariants.FactorialSumCongruences
