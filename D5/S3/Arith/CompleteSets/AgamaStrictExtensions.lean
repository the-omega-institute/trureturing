/- GID: D5/S3/Arith/CompleteSets/AgamaStrictExtensions
   generality: G
   mirror-B: D5/B/S3/Arith/CompleteSets/AgamaStrictExtensions
   mirror-E: none(waiver:theoretical)
   anchors: [mathlib/module/Mathlib.Algebra.Order.BigOperators.Group.Finset, mathlib/module/Mathlib.Data.Finset.SDiff]
   utility: none
   digest: Every number of additions at least two is possible, and a single addition is possible exactly outside the singletons {1} and {2}. -/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.SDiff
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Classify the possible added cardinalities of strict complete extensions of a
finite positive set. Agama's Corollary 1 gives existence without a bound on the
number of additions. Here the completing point is built from the sum and product. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.CompleteSets.AgamaStrictExtensions

open Finset

/-- A finite set of positive natural numbers, including the empty set. -/
private def Positive (T : Finset ℕ) : Prop := ∀ x ∈ T, 0 < x

-- Agama's completeness predicate, expressed by natural divisibility on positive sets.
local notation3 "Complete " A:arg => (∑ a ∈ A, a) ∣ (∏ a ∈ A, a)

private def StrictCompleteExtension (T U : Finset ℕ) : Prop :=
  T ⊂ U ∧ Positive U ∧ Complete U

private theorem positive_insert {T : Finset ℕ} {x : ℕ} (hT : Positive T) (hx : 0 < x) :
    Positive (insert x T) := by
  intro y hy
  rcases mem_insert.mp hy with rfl | hy
  · exact hx
  · exact hT y hy

private theorem le_sum_of_mem {T : Finset ℕ} {x : ℕ} (hx : x ∈ T) :
    x ≤ ∑ y ∈ T, y :=
  single_le_sum (f := id) (by simp) hx

private theorem strict_insert {T : Finset ℕ} {x : ℕ} (hx : x ∉ T) : T ⊂ insert x T :=
  (ssubset_iff_of_subset (subset_insert x T)).mpr ⟨x, mem_insert_self _ _, hx⟩

private theorem complete_singleton (x : ℕ) : Complete ({x} : Finset ℕ) :=
  ⟨1, by simp⟩

private theorem complete_one_two_three : Complete ({1, 2, 3} : Finset ℕ) :=
  ⟨1, by norm_num [sum_insert, prod_insert]⟩

/-- The only positive sets of product at most two. -/
private theorem prod_le_two_iff {T : Finset ℕ} (hT : Positive T) :
    (∏ x ∈ T, x) ≤ 2 ↔ T = ∅ ∨ T = {1} ∨ T = {2} ∨ T = {1, 2} := by
  constructor
  · intro hP
    have hsub : ∀ x ∈ T, x = 1 ∨ x = 2 := by
      intro x hx
      have hle := (single_le_prod (f := id) (fun y hy ↦ Nat.succ_le_of_lt (hT y hy)) hx).trans hP
      specialize hT x hx
      change x ≤ 2 at hle
      omega
    by_cases h1 : 1 ∈ T <;> by_cases h2 : 2 ∈ T
    · right; right; right
      ext x
      simp only [mem_insert, mem_singleton]
      constructor
      · exact hsub x
      · rintro (rfl | rfl) <;> assumption
    · right; left
      ext x
      simp only [mem_singleton]
      constructor
      · intro hx
        rcases hsub x hx with rfl | rfl
        · rfl
        · exact (h2 hx).elim
      · rintro rfl
        exact h1
    · right; right; left
      ext x
      simp only [mem_singleton]
      constructor
      · intro hx
        rcases hsub x hx with rfl | rfl
        · exact (h1 hx).elim
        · rfl
      · rintro rfl
        exact h2
    · left
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      rcases hsub x hx with rfl | rfl <;> contradiction
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num [prod_insert]

/-- When the product is at least three, the proposed point is positive and fresh. -/
private theorem complete_insert_of_three_le_prod {T : Finset ℕ} (hT : Positive T)
    (hP : 3 ≤ ∏ x ∈ T, x) :
    let a := ((∏ x ∈ T, x) - 1) * (∑ x ∈ T, x)
    a ∉ T ∧ 0 < a ∧ Complete (insert a T) := by
  let P := ∏ x ∈ T, x
  let S := ∑ x ∈ T, x
  let a := (P - 1) * S
  change a ∉ T ∧ 0 < a ∧ Complete (insert a T)
  have hne : T.Nonempty := by
    by_contra! h
    simp [h] at hP
  obtain ⟨x, hx⟩ := hne
  have hS : 0 < S := (hT x hx).trans_le (le_sum_of_mem hx)
  have hlarge : S < a := by
    have hmul : 1 < P - 1 := by
      change 3 ≤ P at hP
      omega
    simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hmul hS
  have hafresh : a ∉ T := fun ha ↦ (not_le_of_gt hlarge) (le_sum_of_mem ha)
  refine ⟨hafresh, hS.trans hlarge, P - 1, ?_⟩
  rw [prod_insert hafresh, sum_insert hafresh]
  rw [mul_comm (a + S)]
  change a * P = (P - 1) * (a + S)
  have hshift : P - 1 + 1 = P := by
    change 3 ≤ P at hP
    omega
  calc
    a * P = (P - 1) * (P * S) := by dsimp [a]; ring
    _ = (P - 1) * (a + S) := by rw [← hshift, add_mul, one_mul]

/-- A fresh positive point cannot complete the singleton {1}. -/
private theorem not_complete_insert_one {a : ℕ} (ha : 0 < a) (hne : a ≠ 1) :
    ¬ Complete (insert a ({1} : Finset ℕ)) := by
  have hfresh : a ∉ ({1} : Finset ℕ) := by simpa using hne
  rw [prod_insert hfresh, sum_insert hfresh, prod_singleton, sum_singleton, mul_one]
  intro hd
  have := Nat.le_of_dvd ha hd
  omega

/-- A fresh positive point cannot complete the singleton {2}. -/
private theorem not_complete_insert_two {a : ℕ} (ha : 0 < a) (hne : a ≠ 2) :
    ¬ Complete (insert a ({2} : Finset ℕ)) := by
  have hfresh : a ∉ ({2} : Finset ℕ) := by simpa using hne
  rintro ⟨k, hk⟩
  rw [prod_insert hfresh, sum_insert hfresh, prod_singleton, sum_singleton, mul_comm (a + 2)] at hk
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp at hk
    omega
  have hk2 : k < 2 := by
    by_contra! h
    have hmul := Nat.mul_le_mul_right (a + 2) h
    rw [← hk] at hmul
    omega
  have hk1 : k = 1 := by omega
  rw [hk1, one_mul] at hk
  omega

private theorem exists_fresh_complete_insert_iff {T : Finset ℕ} (hT : Positive T) :
    (∃ a : ℕ, a ∉ T ∧ 0 < a ∧ Complete (insert a T)) ↔ T ≠ {1} ∧ T ≠ {2} := by
  constructor
  · rintro ⟨a, hfresh, ha, hc⟩
    exact ⟨fun h ↦ not_complete_insert_one ha (by simpa [h] using hfresh) (h ▸ hc),
      fun h ↦ not_complete_insert_two ha (by simpa [h] using hfresh) (h ▸ hc)⟩
  · rintro ⟨h1, h2⟩
    by_cases hP : 3 ≤ ∏ x ∈ T, x
    · exact ⟨_, complete_insert_of_three_le_prod hT hP⟩
    · rcases (prod_le_two_iff hT).mp (by omega) with rfl | h | h | rfl
      · exact ⟨1, notMem_empty _, Nat.one_pos, by simpa only [insert_empty_eq] using complete_singleton 1⟩
      · exact (h1 h).elim
      · exact (h2 h).elim
      · refine ⟨3, by decide, by decide, ?_⟩
        rw [show insert 3 ({1, 2} : Finset ℕ) = {1, 2, 3} by decide]
        exact complete_one_two_three

/-- The added cardinality is one exactly away from the two exceptional singletons. -/
private theorem exists_strict_complete_extension_card_one_iff {T : Finset ℕ} (hT : Positive T) :
    (∃ U, StrictCompleteExtension T U ∧ (U \ T).card = 1) ↔ T ≠ {1} ∧ T ≠ {2} := by
  rw [← exists_fresh_complete_insert_iff hT]
  constructor
  · rintro ⟨U, ⟨hsub, hU, hC⟩, hcard⟩
    have hsize := card_sdiff_add_card_eq_card hsub.subset
    rw [hcard, add_comm] at hsize
    obtain ⟨a, ha, rfl⟩ := exists_eq_insert_iff.mpr ⟨hsub.subset, hsize⟩
    exact ⟨a, ha, hU a (mem_insert_self a T), hC⟩
  · rintro ⟨a, hafresh, ha, hC⟩
    exact ⟨insert a T, ⟨strict_insert hafresh, positive_insert hT ha, hC⟩,
      by simp [insert_sdiff_cancel hafresh]⟩

private theorem exists_insert_with_large_prod {T : Finset ℕ} (hT : Positive T) :
    ∃ a : ℕ, a ∉ T ∧ Positive (insert a T) ∧ 3 ≤ ∏ x ∈ insert a T, x := by
  let a := (∑ x ∈ T, x) + 3
  have ha : 3 ≤ a := by dsimp [a]; omega
  have hafresh : a ∉ T := by
    intro hm
    have := le_sum_of_mem hm
    dsimp [a] at this
    omega
  refine ⟨a, hafresh, positive_insert hT (by omega), ?_⟩
  rw [prod_insert hafresh]
  have hP : 1 ≤ ∏ x ∈ T, x := one_le_prod fun x hx ↦ Nat.succ_le_of_lt (hT x hx)
  exact ha.trans (by simpa only [mul_one] using Nat.mul_le_mul_left a hP)

private theorem strict_extension_card_pos {T U : Finset ℕ} (h : T ⊂ U) :
    0 < (U \ T).card := by
  obtain ⟨a, ha, hnot⟩ := exists_of_ssubset h
  exact card_pos.mpr ⟨a, mem_sdiff.mpr ⟨ha, hnot⟩⟩

private theorem strict_extension_after_insert {T U : Finset ℕ} {a : ℕ}
    (ha : a ∉ T) (h : StrictCompleteExtension (insert a T) U) :
    StrictCompleteExtension T U ∧ (U \ T).card = (U \ insert a T).card + 1 := by
  have hmem : a ∈ U \ T := mem_sdiff.mpr ⟨h.1.subset (mem_insert_self a T), ha⟩
  have hcard := card_erase_of_mem hmem
  rw [← sdiff_insert] at hcard
  have hpos := card_pos.mpr (show (U \ T).Nonempty from ⟨a, hmem⟩)
  exact ⟨⟨(strict_insert ha).trans h.1, h.2⟩, by omega⟩

private theorem exists_extension_card_succ_of_three_le_prod
    (n : ℕ) {T : Finset ℕ} (hT : Positive T) (hP : 3 ≤ ∏ x ∈ T, x) :
    ∃ U, StrictCompleteExtension T U ∧ (U \ T).card = n + 1 := by
  induction n generalizing T with
  | zero =>
    obtain ⟨ha, hpos, hc⟩ := complete_insert_of_three_le_prod hT hP
    exact ⟨_, ⟨strict_insert ha, positive_insert hT hpos, hc⟩,
      by rw [insert_sdiff_cancel ha, card_singleton]⟩
  | succ n ih =>
    obtain ⟨a, ha, hPos, hProd⟩ := exists_insert_with_large_prod hT
    obtain ⟨U, h, hcard⟩ := ih hPos hProd
    obtain ⟨hU, hstep⟩ := strict_extension_after_insert ha h
    exact ⟨U, hU, by omega⟩

/-- Every positive input has a complete strict extension with any prescribed number
of additions of at least two. -/
private theorem exists_strict_complete_extension_exact {T : Finset ℕ} (hT : Positive T)
    {n : ℕ} (hn : 2 ≤ n) :
    ∃ U, StrictCompleteExtension T U ∧ (U \ T).card = n := by
  obtain ⟨a, ha, hPos, hProd⟩ := exists_insert_with_large_prod hT
  obtain ⟨U, h, hcard⟩ := exists_extension_card_succ_of_three_le_prod (n - 2) hPos hProd
  obtain ⟨hU, hstep⟩ := strict_extension_after_insert ha h
  exact ⟨U, hU, by omega⟩

/-- The exact possible sizes of the difference between a strict complete extension
and its finite positive input. -/
theorem exists_strict_complete_extension_iff {T : Finset ℕ} (hT : ∀ x ∈ T, 0 < x)
    {n : ℕ} :
    (∃ U : Finset ℕ, (T ⊂ U ∧ (∀ x ∈ U, 0 < x) ∧
      (∑ x ∈ U, x) ∣ (∏ x ∈ U, x)) ∧ (U \ T).card = n) ↔
    2 ≤ n ∨ (n = 1 ∧ T ≠ {1} ∧ T ≠ {2}) := by
  change (∃ U, StrictCompleteExtension T U ∧ (U \ T).card = n) ↔ _
  constructor
  · rintro ⟨U, hU, hcard⟩
    by_cases hn : 2 ≤ n
    · exact Or.inl hn
    · have hpos := strict_extension_card_pos hU.1
      have hOne : n = 1 := by omega
      exact Or.inr ⟨hOne, (exists_strict_complete_extension_card_one_iff hT).mp
        ⟨U, hU, hcard.trans hOne⟩⟩
  · rintro (hn | ⟨rfl, h1, h2⟩)
    · exact exists_strict_complete_extension_exact hT hn
    · exact (exists_strict_complete_extension_card_one_iff hT).mpr ⟨h1, h2⟩

end D5.S3.Arith.CompleteSets.AgamaStrictExtensions
