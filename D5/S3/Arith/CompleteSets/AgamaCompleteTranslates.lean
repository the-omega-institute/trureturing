/- GID: D5/S3/Arith/CompleteSets/AgamaCompleteTranslates
   generality: G
   mirror-B: D5/B/S3/Arith/CompleteSets/AgamaCompleteTranslates
   mirror-E: none(waiver:theoretical)
   anchors: [mathlib/module/Mathlib.Algebra.Group.Pointwise.Finset.Basic, mathlib/module/Mathlib.RingTheory.Coprime.Basic]
   utility: none
   digest: The complete shifts of {3, 6} are exactly {-9, -6, -5, -4, -3, 0}, and zero works below any positive bound. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-! Determine the complete translates of {3, 6} and the effect of the free bound in Agama's
*Complete sets*, arXiv:1802.05124v2, §5, Question 2. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators Pointwise

namespace D5.S3.Arith.CompleteSets.AgamaCompleteTranslates

-- Write Agama's sum-divides-product predicate directly in theorem statements.
local notation3 "Complete " A:arg => (∑ a ∈ A, a) ∣ (∏ a ∈ A, a)

/-- Translation of an actual pair by a singleton translates each element. -/
private theorem pair_add_singleton (a b s : ℤ) :
    ({a, b} : Finset ℤ) + {s} = {a + s, b + s} := by
  ext x
  rw [Finset.mem_add]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, rfl | rfl, z, rfl, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨a, Or.inl rfl, s, rfl, rfl⟩
    · exact ⟨b, Or.inr rfl, s, rfl, rfl⟩

private theorem complete_pair_iff_product {a b : ℤ} (hab : a ≠ b) :
    Complete ({a, b} : Finset ℤ) ↔ a + b ∣ a * b := by
  rw [Finset.sum_pair hab, Finset.prod_pair hab]

/-- The pair criterion in terms of sum and difference, including collapsed pairs. -/
theorem complete_pair_iff (a b : ℤ) :
    Complete ({a, b} : Finset ℤ) ↔
      a = b ∨ 4 * (a + b) ∣ (a + b)^2 - (b - a)^2 := by
  by_cases hab : a = b
  · subst b
    simp
  · rw [complete_pair_iff_product hab, or_iff_right hab,
        show (a + b)^2 - (b - a)^2 = 4 * (a * b) by ring,
        mul_dvd_mul_iff_left (by decide : (4 : ℤ) ≠ 0)]

/-- An odd sum is coprime to four, so it need only divide the squared difference. -/
theorem complete_pair_iff_of_odd_sum {a b : ℤ} (hsum : Odd (a + b)) :
    Complete ({a, b} : Finset ℤ) ↔ a + b ∣ (b - a)^2 := by
  obtain ⟨k, hk⟩ := hsum
  have hab : a ≠ b := by omega
  have hcop : IsCoprime (a + b) (4 : ℤ) := by
    refine ⟨-(a + b + 2), (k + 1)^2, ?_⟩
    rw [hk]
    ring
  have hsq : a + b ∣ (a + b)^2 := by simp [pow_two]
  rw [complete_pair_iff_product hab, ← hcop.dvd_mul_left_iff,
      show 4 * (a * b) = (a + b)^2 - (b - a)^2 by ring, dvd_sub_right hsq]

/-- For distinct elements with even sum, both half-sum and half-difference are integers. -/
theorem complete_pair_iff_of_even_sum {a b : ℤ} (hab : a ≠ b) (hsum : Even (a + b)) :
    Complete ({a, b} : Finset ℤ) ↔
      a + b ∣ ((a + b) / 2)^2 - ((b - a) / 2)^2 := by
  obtain ⟨k, hk⟩ := hsum
  have hmid : (a + b) / 2 = k := by omega
  have hrad : (b - a) / 2 = b - k := by omega
  have hprod : a * b = k^2 - (b - k)^2 := by
    have ha : a = 2 * k - b := by omega
    rw [ha]
    ring
  rw [complete_pair_iff_product hab, hmid, hrad, hprod]

/-- A distinct pair of sum zero has nonzero product. -/
theorem not_complete_pair_of_sum_zero {a b : ℤ} (hab : a ≠ b) (hsum : a + b = 0) :
    ¬ Complete ({a, b} : Finset ℤ) := by
  rw [complete_pair_iff_product hab, hsum, zero_dvd_iff]
  intro hprod
  rcases mul_eq_zero.mp hprod with ha | hb <;> omega

/-- The complete integer translates of the two-element set `{3, 6}`. -/
theorem complete_translate_three_six_iff (s : ℤ) :
    Complete (({3, 6} : Finset ℤ) + {s}) ↔ s ∈ ({-9, -6, -5, -4, -3, 0} : Finset ℤ) := by
  have hsum : (3 + s) + (6 + s) = 2 * s + 9 := by ring
  have hdiff : (6 + s) - (3 + s) = 3 := by ring
  have hodd : Odd ((3 + s) + (6 + s)) := ⟨s + 4, by omega⟩
  rw [pair_add_singleton, complete_pair_iff_of_odd_sum hodd, hsum, hdiff]
  change (2 * s + 9 ∣ 9) ↔ _
  by_cases hbounds : -9 ≤ s ∧ s ≤ 0
  · obtain ⟨hlower, hupper⟩ := hbounds
    interval_cases s <;> decide
  · apply iff_of_false
    · intro hd
      have habs := Int.natAbs_le_of_dvd_ne_zero hd (by decide : (9 : ℤ) ≠ 0)
      change (2 * s + 9).natAbs ≤ 9 at habs
      exact hbounds (by omega)
    · intro hs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      exact hbounds (by omega)

/-- The shifts below an integer bound meet the classification exactly when the
bound exceeds the least complete shift. -/
theorem exists_complete_translate_three_six_iff (M : ℤ) :
    (∃ s : ℤ, s < M ∧ Complete (({3, 6} : Finset ℤ) + {s})) ↔ -9 < M := by
  constructor
  · rintro ⟨s, hsM, hs⟩
    have hs := (complete_translate_three_six_iff s).mp hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    omega
  · intro hM
    exact ⟨-9, hM, (complete_translate_three_six_iff (-9)).mpr (by decide)⟩

/-- The bound `M = -9` fails for the complete set `{3, 6}`. -/
theorem three_six_counterexample_at_neg_nine :
    Complete ({3, 6} : Finset ℤ) ∧
      ¬ ∃ s : ℤ, s < -9 ∧ Complete (({3, 6} : Finset ℤ) + {s}) := by
  constructor
  · rw [complete_pair_iff_product (by decide : (3 : ℤ) ≠ 6)]
    decide
  · rw [exists_complete_translate_three_six_iff]
    exact lt_irrefl _

/-- The zero shift witnesses the assertion for every positive bound. -/
theorem exists_complete_translate_of_pos_bound {F : Finset ℤ} {M : ℤ}
    (hF : Complete F) (hM : 0 < M) :
    ∃ s : ℤ, s < M ∧ Complete (F + {s}) := by
  refine ⟨0, hM, ?_⟩
  rw [show ({0} : Finset ℤ) = 0 from rfl, add_zero]
  exact hF

end D5.S3.Arith.CompleteSets.AgamaCompleteTranslates
