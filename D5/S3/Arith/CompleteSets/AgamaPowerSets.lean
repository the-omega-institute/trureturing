/- GID: D5/S3/Arith/CompleteSets/AgamaPowerSets
   generality: G
   mirror-B: D5/B/S3/Arith/CompleteSets/AgamaPowerSets
   mirror-E: none(waiver:theoretical)
   anchors: [mathlib/module/Mathlib.Algebra.Ring.GeomSum, mathlib/module/Mathlib.RingTheory.Coprime.Lemmas]
   utility: none
   digest: A finite set of positive powers of an integer is complete exactly in the singleton and exceptional cases. -/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Classify the complete power sets in Agama's *Complete sets*, arXiv:1802.05124v2, §5, Question 1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Arith.CompleteSets.AgamaPowerSets

-- Write Agama's sum-divides-product predicate directly in theorem statements.
local notation3 "Complete " A:arg => (∑ a ∈ A, a) ∣ (∏ a ∈ A, a)

/-- The actual finite set of integer powers, with coincidences counted only once. -/
def powerSet (r : ℤ) (n : ℕ) : Finset ℤ :=
  (Finset.Icc 1 n).image fun i => r ^ i

private theorem powerSet_range (r : ℤ) (n : ℕ) :
    powerSet r n = (range n).image (fun i => r ^ (i + 1)) := by
  ext x
  simp only [powerSet, mem_image, mem_Icc, mem_range]
  constructor
  · rintro ⟨i, ⟨hi, hin⟩, rfl⟩
    refine ⟨i - 1, by omega, ?_⟩
    rw [Nat.sub_add_cancel hi]
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 1, ⟨by omega, by omega⟩, rfl⟩

private theorem powerSet_one (r : ℤ) : powerSet r 1 = {r} := by
  rw [powerSet_range]
  simp

private theorem powerSet_zero_base (n : ℕ) (hn : 0 < n) : powerSet 0 n = {0} := by
  ext x
  rw [powerSet_range, mem_image, mem_singleton]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact zero_pow (by omega)
  · rintro rfl
    exact ⟨0, mem_range.mpr hn, by simp⟩

private theorem powerSet_one_base (n : ℕ) (hn : 0 < n) : powerSet 1 n = {1} := by
  ext x
  rw [powerSet_range, mem_image, mem_singleton]
  constructor
  · rintro ⟨i, _, rfl⟩
    simp
  · rintro rfl
    exact ⟨0, mem_range.mpr hn, by simp⟩

private theorem neg_one_pow_cases (i : ℕ) : (-1 : ℤ)^i = -1 ∨ (-1 : ℤ)^i = 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rcases ih with h | h <;> simp [pow_succ, h]

private theorem powerSet_neg_one (n : ℕ) (hn : 2 ≤ n) :
    powerSet (-1) n = {-1, 1} := by
  ext x
  rw [powerSet_range, mem_image, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, _, rfl⟩
    exact neg_one_pow_cases (i + 1)
  · rintro (rfl | rfl)
    · exact ⟨0, mem_range.mpr (by omega), by norm_num⟩
    · exact ⟨1, mem_range.mpr (by omega), by norm_num⟩

private theorem complete_singleton (r : ℤ) : Complete {r} := by
  exact ⟨1, by simp⟩

private theorem not_complete_neg_one (n : ℕ) (hn : 2 ≤ n) :
    ¬ Complete (powerSet (-1) n) := by
  rw [powerSet_neg_one n hn]
  simp

/-- When the absolute value of the base exceeds one, exponents are uniquely
determined by the absolute values of the powers. -/
private theorem power_injective (r : ℤ) (hr : 1 < |r|) :
    Function.Injective (fun i : ℕ => r ^ i) := by
  intro i j h
  apply (pow_right_strictMono₀ hr).injective
  simpa only [abs_pow] using congrArg abs h

private theorem geom_coprime (r : ℤ) (n : ℕ) (hn : 0 < n) :
    IsCoprime (∑ i ∈ range n, r ^ i) r := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  refine ⟨1, -(∑ i ∈ range m, r ^ i), ?_⟩
  rw [geom_sum_succ]
  ring

/-- A complete power set of absolute base greater than one has a unit
geometric sum after extracting the common factor r. -/
private theorem geom_isUnit_of_complete (r : ℤ) (n : ℕ) (hn : 0 < n)
    (hr : 1 < |r|) (hc : Complete (powerSet r n)) :
    IsUnit (∑ i ∈ range n, r ^ i) := by
  have hinj : Set.InjOn (fun i : ℕ => r ^ (i + 1)) ↑(range n) := by
    intro a ha b hb hab
    have := power_injective r hr hab
    omega
  obtain ⟨k, hk⟩ := hc
  rw [powerSet_range, prod_image hinj, sum_image hinj, prod_pow_eq_pow_sum] at hk
  have hs : (∑ i ∈ range n, r ^ (i + 1)) =
      r * (∑ i ∈ range n, r ^ i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [pow_succ']
  rw [hs] at hk
  have hd : (∑ i ∈ range n, r ^ i) ∣ r ^ (∑ i ∈ range n, (i + 1)) :=
    ⟨k * r, by rw [hk]; ring⟩
  exact (geom_coprime r n hn).pow_right.isUnit_of_dvd hd

/-- Signed growth of powers leaves a single two-term exceptional base. -/
private theorem exceptional_of_geom_unit (r : ℤ) (n : ℕ) (hn : 2 ≤ n)
    (hr : 1 < |r|) (hu : IsUnit (∑ i ∈ range n, r ^ i)) :
    r = -2 ∧ n = 2 := by
  let s : ℤ := ∑ i ∈ range n, r ^ i
  change IsUnit s at hu
  have habs : |s| = 1 := Int.isUnit_iff_abs_eq.mp hu
  have hs : s = 1 ∨ s = -1 := by
    rcases le_or_gt 0 s with h | h
    · left
      simpa [abs_of_nonneg h] using habs
    · right
      rw [abs_of_neg h] at habs
      omega
  have hgeom : s * (r - 1) = r ^ n - 1 := geom_sum_mul r n
  have hmono : StrictMono (fun i : ℕ => |r| ^ i) := pow_right_strictMono₀ hr
  have hgrowth : |r| ^ 2 ≤ |r| ^ n := hmono.monotone hn
  have hr2 : 2 ≤ |r| := by omega
  rcases hs with hs | hs
  · have heq : r ^ n = r := by rw [hs] at hgeom; linarith
    have hlt := hmono (show 1 < n by omega)
    change |r| ^ 1 < |r| ^ n at hlt
    rw [pow_one, ← abs_pow, heq] at hlt
    omega
  · have heq : r ^ n = 2 - r := by rw [hs] at hgeom; linarith
    have hub : |r| ^ n ≤ |r| + 2 := by
      rw [← abs_pow, heq]
      exact abs_le.mpr ⟨by linarith [le_abs_self r], by linarith [neg_abs_le r]⟩
    have ha : |r| = 2 := by
      by_contra h
      have h3 : 3 ≤ |r| := by omega
      nlinarith [mul_nonneg (show 0 ≤ |r| - 3 by omega) (show 0 ≤ |r| + 2 by omega)]
    have hn2 : n = 2 := by
      by_contra h
      have hlt := hmono (show 2 < n by omega)
      change |r| ^ 2 < |r| ^ n at hlt
      rw [ha] at hlt hub
      norm_num at hlt hub
      omega
    subst n
    rw [abs_eq (by norm_num : (0 : ℤ) ≤ 2)] at ha
    rcases ha with h | h
    · subst r
      norm_num at heq
    · exact ⟨h, rfl⟩

/-- Exact integer classification of complete finite sets of positive powers. -/
theorem complete_powerSet_iff (r : ℤ) (n : ℕ) (hn : 1 ≤ n) :
    Complete (powerSet r n) ↔ n = 1 ∨ r = 0 ∨ r = 1 ∨ (r = -2 ∧ n = 2) := by
  constructor
  · intro hc
    by_cases h1 : n = 1
    · exact Or.inl h1
    have hn2 : 2 ≤ n := by omega
    by_cases h0 : r = 0
    · exact Or.inr (Or.inl h0)
    by_cases hp : r = 1
    · exact Or.inr (Or.inr (Or.inl hp))
    by_cases hm : r = -1
    · subst r
      exact (not_complete_neg_one n hn2 hc).elim
    have hr : 1 < |r| := by
      rcases le_or_gt 0 r with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    exact Or.inr (Or.inr (Or.inr
      (exceptional_of_geom_unit r n hn2 hr (geom_isUnit_of_complete r n hn hr hc))))
  · rintro (rfl | rfl | rfl | ⟨rfl, rfl⟩)
    · rw [powerSet_one]
      exact complete_singleton r
    · rw [powerSet_zero_base n hn]
      exact complete_singleton 0
    · rw [powerSet_one_base n hn]
      exact complete_singleton 1
    · refine ⟨-4, ?_⟩
      have hset : powerSet (-2) 2 = {-2, 4} := by decide
      rw [hset]
      norm_num

/-- The empty power set has product one and sum zero. -/
theorem not_complete_powerSet_zero (r : ℤ) : ¬ Complete (powerSet r 0) := by
  simp [powerSet_range]

end D5.S3.Arith.CompleteSets.AgamaPowerSets
