/- GID: D5/S1/Words/ZeroCyclicEqualization/KawabeCyclicGapOrder
   generality: G
   mirror-B: D5/B/S1/Words/ZeroCyclicEqualization/KawabeCyclicGapOrder
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ordered selections in circular zero gaps of binary words. -/

/- Escape audit for the public supporting laws is unfinished: https://github.com/the-omega-institute/trureturing/issues/40479 -/

import D5.S1.Words.AssociatedMersenne.CircularWords
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Order.Interval.Finset.Fin

/-! # Cyclic gap selections for binary words

A position labels the gap after the most recent one, including a one at that position.
Consecutive selected positions delimit right-closed arcs. A common-one pair also delimits
an arc, whose one count is constrained by how many distinct selected gaps it contains.
-/

set_option autoImplicit false

namespace Kawabe.CyclicGapOrder

open Finset
open D5.S1.Words.AssociatedMersenne.CircularWords (cycAdd cycAdd_val cycAdd_assoc cycAdd_zero cycAdd_bijective)
open scoped BigOperators

variable {n w : ℕ}

/-- The number of ones in a binary word. -/
def weight (u : Fin n → Bool) : ℕ :=
  (univ.filter fun t => u t = true).card

private def prefixOnes (u : Fin n → Bool) (a : Fin n) : Finset (Fin n) :=
  (Iic a).filter fun t => u t = true

/-- The number of ones through and including the given position. -/
def prefixCount (u : Fin n → Bool) (a : Fin n) : ℕ :=
  (prefixOnes u a).card

/-- Forward circular interval `(a,b]`. Equal endpoints delimit one full circuit. -/
def rightArc (a b : Fin n) : Finset (Fin n) :=
  if a < b then Ioc a b else Ioi a ∪ Iic b

/-- Ones in the forward right-closed circular interval. -/
def arcCount (u : Fin n → Bool) (a b : Fin n) : ℕ :=
  ((rightArc a b).filter fun t => u t = true).card

/-- The zero-based label of the last one at or before `t`, with wraparound. -/
def gapIndex (w : ℕ) [NeZero w] (u : Fin n → Bool) (t : Fin n) : Fin w :=
  cycAdd ⟨w - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne w)) Nat.zero_lt_one⟩
    (prefixCount u t)

/-- Cumulative height through the current position. -/
def height (u v : Fin n → Bool) (t : Fin n) : ℤ :=
  (prefixCount u t : ℤ) - prefixCount v t

private theorem prefix_mono (u : Fin n → Bool) : Monotone (prefixCount u) := by
  intro a b hab
  apply card_le_card
  intro t ht
  simp only [prefixOnes, mem_filter, mem_Iic] at ht ⊢
  exact ⟨ht.1.trans hab, ht.2⟩

theorem prefixCount_le_weight (u : Fin n → Bool) (a : Fin n) :
    prefixCount u a ≤ weight u := by
  apply card_le_card
  intro t ht
  simp only [prefixOnes, mem_filter, mem_Iic] at ht
  simp [ht.2]

private theorem prefix_pos_of_one {u : Fin n → Bool} {a : Fin n} (ha : u a = true) :
    0 < prefixCount u a :=
  card_pos.mpr ⟨a, by simp [prefixOnes, ha]⟩

private theorem prefix_lt_at_one {u : Fin n → Bool} {a b : Fin n}
    (hab : a < b) (hb : u b = true) : prefixCount u a < prefixCount u b := by
  apply card_lt_card
  refine (ssubset_iff_subset_ne).mpr ⟨?_, ?_⟩
  · intro t ht
    simp only [prefixOnes, mem_filter, mem_Iic] at ht ⊢
    exact ⟨ht.1.trans hab.le, ht.2⟩
  · intro he
    have ht : b ∈ prefixOnes u b := by simp [prefixOnes, hb]
    rw [← he] at ht
    exact hab.not_ge (by simpa [prefixOnes, hb] using ht)

/-- In a nonwrapping arc the exact count is the difference of inclusive prefixes. -/
theorem arcCount_of_lt (u : Fin n → Bool) {a b : Fin n} (hab : a < b) :
    prefixCount u a + arcCount u a b = prefixCount u b := by
  have hsubset : prefixOnes u a ⊆ prefixOnes u b := by
    intro t ht
    simp only [prefixOnes, mem_filter, mem_Iic] at ht ⊢
    exact ⟨ht.1.trans hab.le, ht.2⟩
  have harc : prefixOnes u b \ prefixOnes u a =
      (rightArc a b).filter (fun t => u t = true) := by
    ext t
    simp only [prefixOnes, rightArc, ite_eq_left hab, mem_sdiff, mem_filter, mem_Iic, mem_Ioc]
    grind
  simpa [prefixCount, arcCount, harc, Nat.add_comm] using card_sdiff_add_card_eq_card hsubset

/-- The wrapped arc counts the remaining suffix and the inclusive prefix at its end. -/
theorem arcCount_of_le (u : Fin n → Bool) {a b : Fin n} (hba : b ≤ a) :
    prefixCount u a + arcCount u a b = weight u + prefixCount u b := by
  let S := (Ioi a).filter fun t => u t = true
  have hs : Disjoint S (prefixOnes u b) := by
    apply disjoint_left.mpr
    intro t ht ht'
    simp only [S, mem_filter, mem_Ioi, prefixOnes, mem_Iic] at ht ht'
    exact ht.1.not_ge (ht'.1.trans hba)
  have hsplit : (rightArc a b).filter (fun t => u t = true) = S ∪ prefixOnes u b := by
    rw [rightArc, ite_eq_right hba.not_gt, filter_union]
    rfl
  have hcomplement : (univ.filter fun t => u t = true) \ prefixOnes u a = S := by
    ext t
    simp only [prefixOnes, mem_sdiff, mem_filter, mem_univ, true_and, mem_Iic, S, mem_Ioi]
    grind
  have htotal := card_sdiff_add_card_eq_card
    (show prefixOnes u a ⊆ univ.filter (fun t => u t = true) from
      fun t ht => by simp only [prefixOnes, mem_filter, mem_Iic, mem_univ, true_and] at ht ⊢
                     exact ht.2)
  rw [hcomplement] at htotal
  change (prefixOnes u a).card + _ = _ + (prefixOnes u b).card
  rw [arcCount, hsplit, card_union_of_disjoint hs, weight]
  omega

/-- The exact right-closed one count advances the gap label modulo the weight. -/
theorem gapIndex_advance [NeZero w] {u : Fin n → Bool} (hu : weight u = w) (a b : Fin n) :
    gapIndex w u b = cycAdd (gapIndex w u a) (arcCount u a b) := by
  unfold gapIndex
  rw [cycAdd_assoc]
  rcases lt_or_ge a b with hab | hba
  · rw [arcCount_of_lt u hab]
  · rw [arcCount_of_le u hba, hu]
    apply Fin.ext
    simp only [cycAdd_val]
    rw [Nat.add_left_comm, Nat.add_mod_left]

private theorem gapIndex_val_of_pos [NeZero w] {u : Fin n → Bool}
    (hu : weight u = w) {t : Fin n} (ht : 0 < prefixCount u t) :
    (gapIndex w u t).val = prefixCount u t - 1 := by
  have hbound := prefixCount_le_weight u t
  rw [hu] at hbound
  have hw := Nat.pos_of_ne_zero (NeZero.ne w)
  unfold gapIndex
  rw [cycAdd_val]
  change (w - 1 + prefixCount u t) % w = prefixCount u t - 1
  rw [show w - 1 + prefixCount u t = (prefixCount u t - 1) + w by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

private theorem gapIndex_val_of_zero [NeZero w] {u : Fin n → Bool} {t : Fin n}
    (ht : prefixCount u t = 0) : (gapIndex w u t).val = w - 1 := by
  simp [gapIndex, ht, cycAdd_zero]

private theorem gapIndex_mem_Ico [NeZero w] {u : Fin n → Bool} (hu : weight u = w)
    {a b t : Fin n} (ha : u a = true) (hb : u b = true) :
    gapIndex w u t ∈ Ico (gapIndex w u a) (gapIndex w u b) ↔ t ∈ Ico a b := by
  have hpa := prefix_pos_of_one ha
  have hpb := prefix_pos_of_one hb
  have hupper := prefixCount_le_weight u b
  rw [hu] at hupper
  have lower : prefixCount u a ≤ prefixCount u t ↔ a ≤ t := by
    constructor
    · intro h
      exact le_of_not_gt fun hta => (prefix_lt_at_one hta ha).not_ge h
    · exact fun h => prefix_mono u h
  have upper : prefixCount u t < prefixCount u b ↔ t < b := by
    constructor
    · intro h
      exact lt_of_not_ge fun hbt => h.not_ge (prefix_mono u hbt)
    · exact fun h => prefix_lt_at_one h hb
  simp only [mem_Ico, ← Fin.val_fin_le, ← Fin.val_fin_lt,
    gapIndex_val_of_pos hu hpa, gapIndex_val_of_pos hu hpb] at ⊢
  by_cases ht : prefixCount u t = 0
  · rw [gapIndex_val_of_zero ht]
    have hnot : ¬ a ≤ t := fun h => by have := lower.mpr h; omega
    change _ ↔ (a ≤ t ∧ t < b)
    simp [hnot, show ¬ w - 1 < prefixCount u b - 1 by omega]
  · have hpt : 0 < prefixCount u t := Nat.pos_of_ne_zero ht
    rw [gapIndex_val_of_pos hu hpt]
    change (_ ≤ _ ∧ _ < _) ↔ (a ≤ t ∧ t < b)
    rw [← lower, ← upper]
    omega

private theorem selection_arc_bounds [NeZero w] {u : Fin n → Bool} (hu : weight u = w)
    {T : Finset (Fin n)} (hinj : Set.InjOn (gapIndex w u) T)
    {a b : Fin n} (hab : a < b) (ha : u a = true) (hb : u b = true) :
    (T ∩ Ico a b).card ≤ arcCount u a b ∧
      arcCount u a b + T.card ≤ (T ∩ Ico a b).card + w := by
  let positions := T ∩ Ico a b
  let gaps := Ico (gapIndex w u a) (gapIndex w u b)
  have hgap : gaps.card = arcCount u a b := by
    change (Ico (gapIndex w u a) (gapIndex w u b)).card = _
    rw [Fin.card_Ico, gapIndex_val_of_pos hu (prefix_pos_of_one ha),
      gapIndex_val_of_pos hu (prefix_pos_of_one hb)]
    have h := arcCount_of_lt u hab
    have hp := prefix_pos_of_one ha
    omega
  have hinside : positions.card ≤ gaps.card := by
    apply card_le_card_of_injOn (gapIndex w u)
    · intro t ht
      exact (gapIndex_mem_Ico hu ha hb).mpr (mem_inter.mp ht).2
    · intro s hs t ht
      exact hinj (mem_inter.mp hs).1 (mem_inter.mp ht).1
  have houtside : (T \ positions).card ≤ (univ \ gaps).card := by
    apply card_le_card_of_injOn (gapIndex w u)
    · intro t ht
      obtain ⟨ht, hn⟩ := mem_sdiff.mp ht
      exact mem_sdiff.mpr ⟨mem_univ _, fun h =>
        hn (mem_inter.mpr ⟨ht, (gapIndex_mem_Ico hu ha hb).mp h⟩)⟩
    · intro s hs t ht
      exact hinj (mem_sdiff.mp hs).1 (mem_sdiff.mp ht).1
  have hposTotal := card_sdiff_add_card_eq_card (inter_subset_left : positions ⊆ T)
  have hgapTotal := card_sdiff_add_card_eq_card (subset_univ gaps)
  rw [card_univ, Fintype.card_fin] at hgapTotal
  change positions.card ≤ _ ∧ _ ≤ positions.card + _
  constructor
  · rwa [hgap] at hinside
  · change (T \ positions).card + positions.card = T.card at hposTotal
    calc
      _ = gaps.card + ((T \ positions).card + positions.card) :=
        congrArg₂ (· + ·) hgap.symm hposTotal.symm
      _ ≤ positions.card + ((univ \ gaps).card + gaps.card) := by omega
      _ = positions.card + w := congrArg (positions.card + ·) hgapTotal

/-- The oscillation on all common ones is at most the number of gaps missed by the
selection. Full selections force equality and selections missing one gap give variation
at most one. -/
theorem commonOne_height_bound [NeZero w] {u v : Fin n → Bool}
    (hu : weight u = w) (hv : weight v = w) {T : Finset (Fin n)}
    (hU : Set.InjOn (gapIndex w u) T) (hV : Set.InjOn (gapIndex w v) T)
    {a b : Fin n} (hau : u a = true) (hav : v a = true)
    (hbu : u b = true) (hbv : v b = true) :
    |height u v b - height u v a| ≤ (w - T.card : ℕ) := by
  have forward (x y : Fin n) (hxy : x < y)
      (hxu : u x = true) (hxv : v x = true) (hyu : u y = true) (hyv : v y = true) :
      |height u v y - height u v x| ≤ (w - T.card : ℕ) := by
    obtain ⟨hu₁, hu₂⟩ := selection_arc_bounds hu hU hxy hxu hyu
    obtain ⟨hv₁, hv₂⟩ := selection_arc_bounds hv hV hxy hxv hyv
    have huc := arcCount_of_lt u hxy
    have hvc := arcCount_of_lt v hxy
    rw [abs_le]
    unfold height
    omega
  rcases lt_trichotomy a b with hab | rfl | hba
  · exact forward a b hab hau hav hbu hbv
  · simp
  · rw [← abs_neg, neg_sub]
    exact forward b a hba hbu hbv hau hav

end Kawabe.CyclicGapOrder
