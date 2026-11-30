/- GID: D5/S3/Arith/Divisors/RadicalQuotientMinimum
   generality: G
   mirror-B: D5/B/S3/Arith/Divisors/RadicalQuotientMinimum
   mirror-E: none(waiver:symbolic-divisor-sum-minimization)
   anchors: []
   utility: none
   digest: At fixed radical quotient and mandatory prime support, the joint normalized divisor sum has a unique minimum. -/

import D5.S3.Arith.Divisors.UnitaryProductBridge
import Mathlib.Data.Rat.Cast.Order
import Mathlib.NumberTheory.Primorial
import Mathlib.RingTheory.Radical.NatInt

/-! # The normalized divisor sum at fixed radical quotient -/

namespace D5.S3.Arith.Divisors.RadicalQuotientMinimum

open Finset UniqueFactorizationMonoid
open D5.S3.Arith.EulerFormDivisorSum
open D5.S3.Arith.Divisors.UnitaryProductBridge (unitarySum_eq_product)

private theorem quotient_mul_radical (n : ℕ) : n / radical n * radical n = n :=
  Nat.div_mul_cancel radical_dvd_self

private theorem factorization_at_radical_quotient {n p : ℕ} (hn : n ≠ 0)
    (hp : p ∈ n.primeFactors) :
    n.factorization p = (n / radical n).factorization p + 1 := by
  have hpr : p ∈ (radical n).primeFactors := by rwa [Nat.primeFactors_radical]
  have hr := Nat.factorization_eq_one_of_squarefree (squarefree_radical (a := n))
    (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hpr)
  have hq : n / radical n ≠ 0 := by
    intro h
    exact hn (by simpa [h] using (quotient_mul_radical n).symm)
  calc
    n.factorization p = (n / radical n * radical n).factorization p := by
      rw [quotient_mul_radical]
    _ = (n / radical n).factorization p + 1 := by
      rw [Nat.factorization_mul hq (radical_ne_zero (a := n)), Finsupp.add_apply, hr]

/-- An added prime has exponent one and gives the same multiplier to both
normalized divisor sums. -/
private theorem normalized_joint_eq_mul_extra_support {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hquot : a / radical a = b / radical b) (hsub : a.primeFactors ⊆ b.primeFactors) :
    ((unitarySum b : ℚ) + (squarefreeSum b : ℚ)) / b =
      (((unitarySum a : ℚ) + (squarefreeSum a : ℚ)) / a) *
        ∏ p ∈ b.primeFactors \ a.primeFactors, (1 + (p : ℚ)⁻¹) := by
  let extra := b.primeFactors \ a.primeFactors
  have hexponent (p : ℕ) (hp : p ∈ a.primeFactors) :
      b.factorization p = a.factorization p := by
    rw [factorization_at_radical_quotient hb (hsub hp),
      factorization_at_radical_quotient ha hp, hquot]
  have hone (p : ℕ) (hp : p ∈ extra) : b.factorization p = 1 := by
    have hp' := mem_sdiff.mp hp
    have hnd : ¬ p ∣ a / radical a := by
      intro hpd
      have hqa : a / radical a ∣ a := ⟨radical a, (quotient_mul_radical a).symm⟩
      exact hp'.2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp'.1,
        hpd.trans hqa, ha⟩)
    rw [factorization_at_radical_quotient hb hp'.1, ← hquot,
      Nat.factorization_eq_zero_of_not_dvd hnd, zero_add]
  have haU : (unitarySum a : ℚ) =
      ∏ p ∈ a.primeFactors, ((p : ℚ) ^ a.factorization p + 1) := by
    exact_mod_cast unitarySum_eq_product a ha
  have hbU : (unitarySum b : ℚ) =
      ∏ p ∈ b.primeFactors, ((p : ℚ) ^ b.factorization p + 1) := by
    exact_mod_cast unitarySum_eq_product b hb
  have haS : (squarefreeSum a : ℚ) = ∏ p ∈ a.primeFactors, ((p : ℚ) + 1) := by
    exact_mod_cast squarefreeSum_eq_product a ha
  have hbS : (squarefreeSum b : ℚ) = ∏ p ∈ b.primeFactors, ((p : ℚ) + 1) := by
    exact_mod_cast squarefreeSum_eq_product b hb
  have hU : (unitarySum b : ℚ) = (∏ p ∈ extra, ((p : ℚ) + 1)) * unitarySum a := by
    rw [hbU, haU, ← prod_sdiff hsub]
    congr 1
    · exact prod_congr rfl (fun p hp => by rw [hone p hp, pow_one])
    · exact prod_congr rfl (fun p hp => by rw [hexponent p hp])
  have hS : (squarefreeSum b : ℚ) = (∏ p ∈ extra, ((p : ℚ) + 1)) * squarefreeSum a := by
    rw [hbS, haS]
    exact (prod_sdiff hsub).symm
  have hrad : radical b = (∏ p ∈ extra, p) * radical a := by
    simpa only [Nat.radical_eq_prod_primeFactors] using
      (prod_sdiff (f := fun p : ℕ => p) hsub).symm
  have hbmul : b = (∏ p ∈ extra, p) * a := by
    calc
      b = b / radical b * radical b := (quotient_mul_radical b).symm
      _ = (∏ p ∈ extra, p) * (a / radical a * radical a) := by
        rw [← hquot, hrad]
        ac_rfl
      _ = _ := by rw [quotient_mul_radical]
  have hbcast : (b : ℚ) = (∏ p ∈ extra, (p : ℚ)) * (a : ℚ) := by
    simpa only [Nat.cast_mul, Nat.cast_prod] using congrArg (fun k : ℕ => (k : ℚ)) hbmul
  have hrecip :
      (∏ p ∈ extra, ((p : ℚ) + 1)) / (∏ p ∈ extra, (p : ℚ)) =
        ∏ p ∈ extra, (1 + (p : ℚ)⁻¹) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have hp0 : (p : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).ne_zero
    rw [add_div, div_self hp0, one_div]
  rw [hU, hS, ← mul_add, hbcast, ← div_mul_div_comm, hrecip, mul_comm]

/-- The mandatory prime support attains the minimum, with equality only at
the primorial times the radical quotient. -/
theorem normalized_divisor_sum_minimum_at_primorial (m : ℕ) (hm : 0 < m) :
    let a := m * primorial m
    let J : ℕ → ℚ := fun n => ((unitarySum n : ℚ) + (squarefreeSum n : ℚ)) / n
    0 < a ∧ a / radical a = m ∧ Nat.primesLE m ⊆ a.primeFactors ∧
      ∀ n : ℕ, 0 < n → n / radical n = m → Nat.primesLE m ⊆ n.primeFactors →
        J a ≤ J n ∧ (J a = J n ↔ n = a) := by
  dsimp only
  let a := m * primorial m
  let J : ℕ → ℚ := fun n => ((unitarySum n : ℚ) + (squarefreeSum n : ℚ)) / n
  have ha : 0 < a := Nat.mul_pos hm (primorial_pos m)
  have hmSupport : m.primeFactors ⊆ Nat.primesLE m := by
    rw [← primeFactors_primorial]
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primeFactors.mpr ⟨hprime,
      hprime.dvd_primorial_iff.mpr (Nat.le_of_dvd hm (Nat.dvd_of_mem_primeFactors hp)),
      primorial_ne_zero m⟩
  have haSupport : a.primeFactors = Nat.primesLE m := by
    change (m * primorial m).primeFactors = _
    rw [Nat.primeFactors_mul hm.ne' (primorial_ne_zero m), primeFactors_primorial,
      union_eq_right.mpr hmSupport]
  have hrad : radical a = primorial m := by
    rw [Nat.radical_eq_prod_primeFactors, haSupport, primorial_eq_prod_primesLE]
  have hquot : a / radical a = m := by
    rw [hrad]
    exact Nat.mul_div_cancel m (primorial_pos m)
  refine ⟨ha, hquot, haSupport.symm ▸ Finset.Subset.rfl, ?_⟩
  intro n hn hquotn hsupport
  change J a ≤ J n ∧ (J a = J n ↔ n = a)
  have hsub : a.primeFactors ⊆ n.primeFactors := by rwa [haSupport]
  let extra := n.primeFactors \ a.primeFactors
  let factor : ℕ → ℚ := fun p => 1 + (p : ℚ)⁻¹
  have hJ : J n = J a * ∏ p ∈ extra, factor p :=
    normalized_joint_eq_mul_extra_support ha.ne' hn.ne' (hquot.trans hquotn.symm) hsub
  have hunit : 0 < unitarySum a := by
    rw [unitarySum_eq_product a ha.ne']
    exact prod_pos (fun _ _ => by positivity)
  have hJa : 0 < J a := by
    exact div_pos (add_pos_of_pos_of_nonneg (by exact_mod_cast hunit) (by positivity))
      (by exact_mod_cast ha)
  have hfactor (p : ℕ) (hp : p ∈ extra) : 1 < factor p := by
    have hp' : (0 : ℚ) < p := by
      exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1).pos
    exact lt_add_of_pos_right _ (inv_pos.mpr hp')
  have hfactorLe (p : ℕ) (hp : p ∈ extra) : 1 ≤ factor p := (hfactor p hp).le
  have hle : J a ≤ J n := by
    calc
      J a = J a * 1 := (mul_one _).symm
      _ ≤ J a * ∏ p ∈ extra, factor p :=
        mul_le_mul_of_nonneg_left (one_le_prod₀ hfactorLe) hJa.le
      _ = J n := hJ.symm
  refine ⟨hle, ?_, fun h => by rw [h]⟩
  intro heq
  have hemp : extra = ∅ := by
    by_contra hne
    have hprod : 1 < ∏ p ∈ extra, factor p := by
      simpa only [prod_const_one] using
        (prod_lt_prod_of_nonempty₀ (f := fun _ : ℕ => (1 : ℚ))
          (fun _ _ => zero_lt_one) hfactor (nonempty_iff_ne_empty.mpr hne))
    have hlt : J a < J n := by
      calc
        J a = J a * 1 := (mul_one _).symm
        _ < J a * ∏ p ∈ extra, factor p := mul_lt_mul_of_pos_left hprod hJa
        _ = J n := hJ.symm
    exact hlt.ne heq
  have hsame : n.primeFactors = a.primeFactors :=
    Subset.antisymm (sdiff_eq_empty_iff_subset.mp hemp) hsub
  calc
    n = n / radical n * radical n := (quotient_mul_radical n).symm
    _ = a / radical a * radical a := by
      rw [hquotn, hquot]
      simp only [Nat.radical_eq_prod_primeFactors, hsame]
    _ = a := quotient_mul_radical a

end D5.S3.Arith.Divisors.RadicalQuotientMinimum
