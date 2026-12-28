/- GID: D5/S3/Arith/CyclotomicFields/GoldenAnalyticMoment
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenAnalyticMoment
   mirror-E: none(waiver:finite-golden-analytic-moment-arithmetic)
   anchors: []
   utility: none
   digest: Exact signed reciprocal conductor-five measure on finite residue blocks, arbitrary refinement, and literal annihilator cardinality. -/

import D5.S3.Arith.CyclotomicFields.GoldenRayFiltration
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
open Finset
namespace D5.S3.Arith.CyclotomicFields.GoldenAnalyticMoment
def chi (x : ZMod 5) : ℤ := if x = 0 then 0 else if x = 1 ∨ x = 4 then 1 else -1
def weight (m b : ZMod 5) : ℤ :=
 if m = 1 then (if b = 2 then -1 else if b = 4 then 1 else 0)
 else if m = 2 then (if b = 3 then -1 else if b = 4 then 1 else 0)
 else if m = 3 then (if b = 1 then 1 else if b = 2 then -1 else 0)
 else if m = 4 then (if b = 1 then 1 else if b = 3 then -1 else 0)
 else 0
def pairedIndex (m b j : ZMod 5) : ZMod 5 := m^3 * (3 * (b + m*j) - b)
theorem chi_negates (a : ZMod 5) : chi (3*a) = -chi a := by
 fin_cases a <;> decide
theorem pairedIndex_crt (m b j : ZMod 5) (hm : m ≠ 0) :
 b + m * pairedIndex m b j = 3 * (b + m*j) := by
 fin_cases m <;> fin_cases b <;> fin_cases j <;> (first | contradiction | decide)
theorem signed_weight_block (m b : ZMod 5) (hm : m ≠ 0) :
  (∑ j : ZMod 5, chi (b+m*j) * (j.val : ℤ)) = -5 * weight m b := by
 fin_cases m <;> fin_cases b <;> (first | contradiction | decide)
theorem regularized_weight_block (m b : ZMod 5) (hm : m ≠ 0) :
  (∑ j : ZMod 5, chi (b+m*j) * ((j.val : ℤ) - ((pairedIndex m b j).val : ℤ))) = -10 * weight m b := by
 fin_cases m <;> fin_cases b <;> (first | contradiction | decide)
theorem weight_reflection (m b : ZMod 5) : weight m (m-b) = -weight m b := by
 fin_cases m <;> fin_cases b <;> decide
theorem weight_period_sum (m b : ZMod 5) (hm : m ≠ 0) :
   (∑ j : ZMod 5, weight m (b+m*j)) = 0 := by
 fin_cases m <;> fin_cases b <;> (first | contradiction | decide)
theorem weight_short_distribution (r m b : ZMod 5) (hr : r ≠ 0) (hm : m ≠ 0) :
   (∑ t ∈ Finset.range r.val, weight (r*m) (b+m*(t : ZMod 5))) = weight m b := by
 fin_cases r <;> fin_cases m <;> fin_cases b <;> (first | contradiction | decide)
theorem odd_bound_pow_three (j : ℕ) : 2*j+1 ≤ 3^j := by
 induction j with
 | zero => simp
 | succ j ih =>
   rw [pow_succ]
   omega
theorem odd_denominator_depth (p r j : ℕ) (hp : 3 ≤ p) (h : p^r ∣ 2*j+1) :
 r ≤ j := by
 have h1 : 3^r ≤ p^r := Nat.pow_le_pow_left hp _
 have h2 : p^r ≤ 2*j+1 := Nat.le_of_dvd (by omega) h
 have h3 : 3^r ≤ 3^j := h1.trans (h2.trans (odd_bound_pow_three j))
 exact (Nat.pow_le_pow_iff_right (by decide : 1 < (3:ℕ))).mp h3
theorem first_correction (F : ℚ) :
   (-1 : ℚ) * 2 * 5 * F^2 / (16 * 3) = -5*F^2/24 := by ring
theorem weight_period_range (m n b : ZMod 5) (hn : n ≠ 0) :
 (∑ t ∈ Finset.range 5, weight m (b + n*(t:ZMod 5))) = 0 := by
 fin_cases m <;> fin_cases n <;> fin_cases b <;> (first | contradiction | decide)
theorem weight_period_prefix (m n b : ZMod 5) (hn : n ≠ 0) (q : ℕ) :
 (∑ t ∈ Finset.range (5*q), weight m (b+n*(t:ZMod 5))) = 0 := by
 induction q with
 | zero => simp
 | succ q ih =>
   rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
   simpa only [Nat.cast_add, Nat.cast_mul, show ((5:ℕ):ZMod 5)=0 by decide, zero_mul, zero_add] using weight_period_range m n b hn
theorem weight_full_distribution (r : ℕ) (m b : ZMod 5)
    (hr : (r:ZMod 5) ≠ 0) (hm : m ≠ 0) :
  (∑ t ∈ Finset.range r, weight ((r:ZMod 5)*m) (b+m*(t:ZMod 5))) = weight m b := by
 have hsplit : 5*(r/5)+r%5=r := Nat.div_add_mod r 5
 conv_lhs => rw [← hsplit]
 rw [Finset.sum_range_add]
 have hcast : (((5*(r/5)+r%5:ℕ):ZMod 5)*m) = (r:ZMod 5)*m := by rw [hsplit]
 rw [hcast, weight_period_prefix _ _ _ hm, zero_add]
 have hval : (r:ZMod 5).val = r%5 := by rw [ZMod.val_natCast]
 rw [← hval]
 simpa only [Nat.cast_add, Nat.cast_mul, show ((5:ℕ):ZMod 5)=0 by decide, zero_mul, zero_add] using weight_short_distribution (r:ZMod 5) m b hr hm
/-- The actual ray exponent supplier recovers the same annihilator
from a finite analytic moment with known principal depth. -/
theorem harmonic_annihilator (p k d u e : ℕ) (hp : 0<p) (hu : p.Coprime u) :
 p^k ∣ (p^d*u)*e ↔ p^(k-d) ∣ e :=
 GoldenRayFiltration.scaled_unit_dvd p k d u e hp hu
/-- Exact cardinality of the projected moment annihilator, using the
protected golden ray finite exponent cardinality theorem. -/
theorem harmonic_annihilator_card (p k d u : ℕ) (hp : 0<p) (hu : p.Coprime u) :
 Fintype.card {e : Fin (p^k) // p^k ∣ (p^d*u)*e.val} = p^(min k d) := by
 let E : {e : Fin (p^k) // p^k ∣ (p^d*u)*e.val} ≃ {e : Fin (p^k) // p^(k-d) ∣ e.val} :=
   { toFun := fun e => ⟨e.1, (harmonic_annihilator p k d u e.1.val hp hu).1 e.2⟩
     invFun := fun e => ⟨e.1, (harmonic_annihilator p k d u e.1.val hp hu).2 e.2⟩
     left_inv := fun e => Subtype.ext rfl
     right_inv := fun e => Subtype.ext rfl }
 rw [Fintype.card_congr E, GoldenRayFiltration.power_digit_card p k (k-d) hp (Nat.sub_le _ _)]
 congr 1
 omega
end D5.S3.Arith.CyclotomicFields.GoldenAnalyticMoment
