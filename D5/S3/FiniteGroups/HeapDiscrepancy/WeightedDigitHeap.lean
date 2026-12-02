/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/WeightedDigitHeap
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/WeightedDigitHeap
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: First signed digit collision and transport of weighted XOR heap comparisons. -/

module

import OmegaBuild.Commands
public import OmegaMath.Algebra.BigOperators.Range
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.FinEnum
public import Mathlib.Algebra.Ring.Int.Parity
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Lean.Elab.Tactic.Omega
import Mathlib.Tactic.NormNum

compile_only_with_mathlib

public section

namespace D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap

open Finset

/-- Odd weight multipliers are parametrized by arbitrary signed integers. -/
@[expose] def weight (a : ℕ → ℤ) (i : ℕ) : ℤ := 2 ^ i * (2 * a i + 1)

private def signedSum (m : ℕ) (a e : ℕ → ℤ) : ℤ :=
  Omega.sumRange 0 Int.add (fun i => e i * weight a i) m

private theorem sumRange_eq_sum (m : ℕ) (f : ℕ → ℤ) :
    Omega.sumRange 0 Int.add f m = ∑ i ∈ range m, f i := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ, ← ih]
    rfl

private def Signed (e : ℤ) : Prop := e = -1 ∨ e = 0 ∨ e = 1

private theorem weight_dvd (a : ℕ → ℤ) {k i : ℕ} (h : k ≤ i) :
    (2 : ℤ) ^ k ∣ weight a i := by
  exact (pow_dvd_pow (2 : ℤ) h).trans (dvd_mul_right _ _)

/-- The least nonzero signed digit fixes the odd quotient of the weighted sum. -/
private theorem first_collision_factor (m k : ℕ) (a e : ℕ → ℤ)
    (hk : k < m) (hzero : ∀ i < k, e i = 0)
    (hs : Signed (e k)) (hne : e k ≠ 0) :
    ∃ t : ℤ, signedSum m a e = 2 ^ k * (2 * t + 1) := by
  have hmem : k ∈ range m := mem_range.mpr hk
  have htail : (2 : ℤ) ^ (k + 1) ∣ ∑ i ∈ (range m).erase k, e i * weight a i := by
    apply Finset.dvd_sum
    intro i hi
    have hin := mem_erase.mp hi
    by_cases h : i < k
    · simp [hzero i h]
    · exact dvd_mul_of_dvd_right (weight_dvd a (by omega)) _
  obtain ⟨t, ht⟩ := htail
  have hsplit := sum_erase_add (f := fun i => e i * weight a i) _ hmem
  rw [signedSum, sumRange_eq_sum, ← hsplit, ht]
  rcases hs with h | h | h
  · use t - a k - 1
    rw [h, weight, pow_succ]
    ring
  · exact (hne h).elim
  · use t + a k
    rw [h, weight, pow_succ]
    ring

private theorem odd_factor_exact (k : ℕ) (t : ℤ) :
    (2 : ℤ) ^ k ∣ 2 ^ k * (2 * t + 1) ∧
      ¬ (2 : ℤ) ^ (k + 1) ∣ 2 ^ k * (2 * t + 1) := by
  refine ⟨dvd_mul_right _ _, ?_⟩
  rintro ⟨u, hu⟩
  rw [pow_succ, mul_assoc] at hu
  have h := mul_left_cancel₀ (pow_ne_zero k (by norm_num : (2 : ℤ) ≠ 0)) hu
  omega

/-- Multiplication by two shifts the exact valuation by one. -/
private theorem first_collision_doubled_valuation (m k : ℕ) (a e : ℕ → ℤ)
    (hk : k < m) (hzero : ∀ i < k, e i = 0)
    (hs : Signed (e k)) (hne : e k ≠ 0) :
    (2 : ℤ) ^ (k + 1) ∣ 2 * signedSum m a e ∧
      ¬ (2 : ℤ) ^ (k + 2) ∣ 2 * signedSum m a e := by
  obtain ⟨t, ht⟩ := first_collision_factor m k a e hk hzero hs hne
  have h : 2 * signedSum m a e = 2 ^ (k + 1) * (2 * t + 1) := by
    rw [ht, pow_succ]
    ring
  rw [h]
  exact odd_factor_exact (k + 1) t

/-- At width m, doubled signed sums agree precisely when all collisions below the
highest bit vanish. The condition is vacuous at widths zero and one. -/
private theorem doubled_dvd_iff (m : ℕ) (a e : ℕ → ℤ) (hs : ∀ i < m, Signed (e i)) :
    (2 : ℤ) ^ m ∣ 2 * signedSum m a e ↔ ∀ i, i + 1 < m → e i = 0 := by
  constructor
  · intro hd i hi
    by_contra hn
    have hex : ∃ j, j + 1 < m ∧ e j ≠ 0 := ⟨i, hi, hn⟩
    let k := Nat.find hex
    have hk := Nat.find_spec hex
    have hz : ∀ j < k, e j = 0 := by
      intro j hj
      by_contra hne
      exact Nat.find_min hex hj ⟨by omega, hne⟩
    have hv := first_collision_doubled_valuation m k a e (by omega) hz
      (hs k (by omega)) hk.2
    exact hv.2 ((pow_dvd_pow (2 : ℤ) (by omega : k + 2 ≤ m)).trans hd)
  · intro h
    rw [signedSum, sumRange_eq_sum, mul_sum]
    apply dvd_sum
    intro i hi
    have him := mem_range.mp hi
    by_cases hl : i + 1 < m
    · simp [h i hl]
    · have heq : m = i + 1 := by omega
      rw [heq, weight, pow_succ]
      refine ⟨e i * (2 * a i + 1), ?_⟩
      ring

/-- Signed collision of the bit triple and its XOR heap output. -/
private def collision (x y z : Bool) : ℤ :=
  (x.toInt - y.toInt + z.toInt - (x ^^ y ^^ z).toInt) / 2

private theorem collision_signed (x y z : Bool) : Signed (collision x y z) := by
  cases x <;> cases y <;> cases z <;> unfold Signed <;> decide

private theorem collision_double (x y z : Bool) :
    x.toInt - y.toInt + z.toInt - (x ^^ y ^^ z).toInt = 2 * collision x y z := by
  cases x <;> cases y <;> cases z <;> decide

/-- Collision coordinates of an actual vector-side XOR heap triple. -/
private def collisions {m : ℕ} (x y z : BitVec m) (i : ℕ) : ℤ :=
  collision (x.getLsbD i) (y.getLsbD i) (z.getLsbD i)

/-- Integer lift of the weighted map, with arbitrary cyclic translation. -/
@[expose] def weightedValue {m : ℕ} (a : ℕ → ℤ) (c : ℤ)
    (x : BitVec m) : ℤ :=
  c + Omega.sumRange 0 Int.add (fun i => Bool.toInt (x.getLsbD i) * weight a i) m

/-- The signed cyclic discrepancy is twice the weighted signed collision sum. -/
private theorem heap_discrepancy {m : ℕ} (a : ℕ → ℤ) (c : ℤ) (x y z : BitVec m) :
    weightedValue a c x + weightedValue a c z -
      (weightedValue a c y + weightedValue a c (x ^^^ y ^^^ z)) =
        2 * signedSum m a (collisions x y z) := by
  simp only [weightedValue, signedSum, sumRange_eq_sum]
  rw [mul_sum]
  calc
    _ = (∑ i ∈ range m, Bool.toInt (x.getLsbD i) * weight a i) +
          (∑ i ∈ range m, Bool.toInt (z.getLsbD i) * weight a i) -
          ((∑ i ∈ range m, Bool.toInt (y.getLsbD i) * weight a i) +
           (∑ i ∈ range m, Bool.toInt ((x ^^^ y ^^^ z).getLsbD i) * weight a i)) := by ring
    _ = _ := by
      rw [← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      simp only [BitVec.getLsbD_xor, collisions]
      have hb := collision_double (x.getLsbD i) (y.getLsbD i) (z.getLsbD i)
      calc
        _ = (Bool.toInt (x.getLsbD i) - Bool.toInt (y.getLsbD i) + Bool.toInt (z.getLsbD i) -
              Bool.toInt (x.getLsbD i ^^ y.getLsbD i ^^ z.getLsbD i)) * weight a i := by ring
        _ = _ := by rw [hb]; ring

private theorem difference_dvd_succ (m : ℕ) (a e : ℕ → ℤ)
    (hz : ∀ i, i + 1 < m → e i = 0) :
    (2 : ℤ) ^ (m + 1) ∣ 2 * signedSum m a e - 2 * signedSum m (fun _ => 0) e := by
  rw [signedSum, signedSum, sumRange_eq_sum, sumRange_eq_sum, mul_sum, mul_sum,
    ← sum_sub_distrib]
  apply dvd_sum
  intro i hi
  have him := mem_range.mp hi
  by_cases hl : i + 1 < m
  · simp [hz i hl]
  · have heq : m = i + 1 := by omega
    rw [heq, weight, weight, pow_succ, pow_succ]
    refine ⟨e i * a i, ?_⟩
    ring

private theorem base_from_lift (m : ℕ) (d t : ℤ)
    (h : (2 : ℤ) ^ (m + 1) ∣ d + 2 ^ m * t) : (2 : ℤ) ^ m ∣ d := by
  have hd := (pow_dvd_pow (2 : ℤ) (Nat.le_succ m)).trans h
  have hsub := dvd_sub hd (dvd_mul_right ((2 : ℤ) ^ m) t)
  simpa using hsub

/-- Every high-bit correction has the same success predicate as for ordinary digits. -/
private theorem corrected_agreement_iff (m : ℕ) (a e : ℕ → ℤ) (t : ℤ)
    (hs : ∀ i < m, Signed (e i)) :
    (2 : ℤ) ^ (m + 1) ∣ 2 * signedSum m a e + 2 ^ m * t ↔
      (2 : ℤ) ^ (m + 1) ∣ 2 * signedSum m (fun _ => 0) e + 2 ^ m * t := by
  constructor
  · intro h
    have hzero := (doubled_dvd_iff m a e hs).mp (base_from_lift m _ t h)
    have hd := dvd_sub h (difference_dvd_succ m a e hzero)
    convert hd using 1
    ring
  · intro h
    have hzero := (doubled_dvd_iff m (fun _ => 0) e hs).mp (base_from_lift m _ t h)
    have hd := dvd_add h (difference_dvd_succ m a e hzero)
    convert hd using 1
    ring

/-- A lift is a low word and its highest bit. -/
abbrev LiftWord (m : ℕ) := BitVec m × Bool

/-- A Boolean switch changes the highest bit while preserving the low word. -/
@[expose] def switchValue {m : ℕ} (a : ℕ → ℤ) (c : ℤ)
    (f : BitVec m → Bool) (x : LiftWord m) : ℤ :=
  weightedValue a c x.1 + 2 ^ m * Bool.toInt (x.2 ^^ f x.1)

/-- The vector-side heap on the low word and the highest bit. -/
@[expose] def liftHeap {m : ℕ} (x y z : LiftWord m) : LiftWord m :=
  (x.1 ^^^ y.1 ^^^ z.1, x.2 ^^ y.2 ^^ z.2)

@[expose] def switchAgrees {m : ℕ} (a : ℕ → ℤ) (c : ℤ)
    (f : BitVec m → Bool) (x y z : LiftWord m) : Prop :=
  switchValue a c f x + switchValue a c f z ≡
    switchValue a c f y + switchValue a c f (liftHeap x y z) [ZMOD (2 : ℤ) ^ (m + 1)]

private theorem switch_discrepancy {m : ℕ} (a : ℕ → ℤ) (c : ℤ)
    (f : BitVec m → Bool) (x y z : LiftWord m) :
    switchValue a c f x + switchValue a c f z -
      (switchValue a c f y + switchValue a c f (liftHeap x y z)) =
      2 * signedSum m a (collisions x.1 y.1 z.1) + 2 ^ m *
        (Bool.toInt (x.2 ^^ f x.1) - Bool.toInt (y.2 ^^ f y.1) + Bool.toInt (z.2 ^^ f z.1) -
          Bool.toInt ((liftHeap x y z).2 ^^ f (liftHeap x y z).1)) := by
  simp only [switchValue]
  have h := heap_discrepancy a c x.1 y.1 z.1
  change _ - (weightedValue a c y.1 + 2 ^ m * Bool.toInt (y.2 ^^ f y.1) +
    (weightedValue a c (x.1 ^^^ y.1 ^^^ z.1) +
      2 ^ m * Bool.toInt ((liftHeap x y z).2 ^^ f (liftHeap x y z).1))) = _
  rw [← h]
  ring

/-- Pointwise equality of switched lift agreement for any odd weights and ordinary digits. -/
theorem switch_agrees_iff {m : ℕ} (a : ℕ → ℤ) (c : ℤ)
    (f : BitVec m → Bool) (x y z : LiftWord m) :
    (switchValue a c f x + switchValue a c f z ≡
      switchValue a c f y + switchValue a c f (liftHeap x y z) [ZMOD (2 : ℤ) ^ (m + 1)]) ↔
        switchAgrees (fun _ => 0) 0 f x y z := by
  change switchAgrees a c f x y z ↔ _
  have criterion (b : ℕ → ℤ) (d : ℤ) :
      switchAgrees b d f x y z ↔
        (2 : ℤ) ^ (m + 1) ∣ 2 * signedSum m b (collisions x.1 y.1 z.1) + 2 ^ m *
          (Bool.toInt (x.2 ^^ f x.1) - Bool.toInt (y.2 ^^ f y.1) + Bool.toInt (z.2 ^^ f z.1) -
            Bool.toInt ((liftHeap x y z).2 ^^ f (liftHeap x y z).1)) := by
    rw [switchAgrees, Int.modEq_iff_dvd, ← Int.dvd_neg, neg_sub, switch_discrepancy]
  rw [criterion, criterion]
  exact corrected_agreement_iff m a _ _ (fun _ _ => collision_signed _ _ _)

instance {m : ℕ} (a : ℕ → ℤ) (c : ℤ) (f : BitVec m → Bool) (x y z : LiftWord m) :
    Decidable (switchAgrees a c f x y z) := by
  unfold switchAgrees
  infer_instance

/-- Count agreements on the sampled ordered triples, defaulting to all lifted words. -/
@[expose] def switchScore {m : ℕ} (a : ℕ → ℤ) (c : ℤ) (f : BitVec m → Bool)
    (sample : Finset (LiftWord m × LiftWord m × LiftWord m) := univ) : ℕ :=
  (sample.filter fun t : LiftWord m × LiftWord m × LiftWord m =>
    switchAgrees a c f t.1 t.2.1 t.2.2).card

/-- Every switched sample has the ordinary digit score, including the full triple table. -/
theorem switchScore_eq {m : ℕ} (a : ℕ → ℤ) (c : ℤ) (f : BitVec m → Bool)
    (sample : Finset (LiftWord m × LiftWord m × LiftWord m) := univ) :
    switchScore a c f sample = switchScore (fun _ => 0) 0 f sample := by
  unfold switchScore
  congr 1
  ext t
  simp only [mem_filter]
  exact and_congr_right fun _ => switch_agrees_iff a c f t.1 t.2.1 t.2.2

end D5.S3.FiniteGroups.HeapDiscrepancy.WeightedDigitHeap
