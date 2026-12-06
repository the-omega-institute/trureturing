/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments.threeNode_minimum_lengths; premises=D5/S3/Combinatorics/EdgeLabeling/DDMOGThreeNodeOrnaments/FiniteSearch.exists_nonzero_signedSum
   digest: Minimum common cycle lengths for exactly three unshifted attachment nodes. -/

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.FiniteSearch
import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments.WeightedSum

/-! Minimum common lengths for three-node directed-cycle ornaments. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments

variable {α : Type*} [Fintype α]

/-- The actual ornament label, with the base order added to the one-based offset. -/
def label {m : ℕ} (n : ℕ) (offset : α ≃ Fin m) (v : α) : ℕ :=
  n + (offset v).val + 1

def magnitudes (w : α → ℤ) : Finset ℕ :=
  univ.image (fun v => (w v).natAbs)

def group (w : α → ℤ) (k : ℕ) : Finset α :=
  univ.filter (fun v => (w v).natAbs = k)

def positive (w : α → ℤ) (k : ℕ) : Finset α :=
  univ.filter (fun v => w v = (k : ℤ))

def negative (w : α → ℤ) (k : ℕ) : Finset α :=
  univ.filter (fun v => w v = -(k : ℤ))

/-- Under the unshifted convention a positive internal weight sends its vertex to the
base node with that label. A negative internal weight receives the arc from that node. -/
def Balanced {m : ℕ} (n : ℕ) (offset : α ≃ Fin m) (w : α → ℤ) : Prop :=
  ∀ k ∈ magnitudes w,
    ∑ v ∈ positive w k, label n offset v = ∑ v ∈ negative w k, label n offset v

private def groupSizes (w : α → ℤ) : Multiset ℕ :=
  (magnitudes w).val.map (fun k => (group w k).card)

private theorem mem_magnitudes (w : α → ℤ) (v : α) : (w v).natAbs ∈ magnitudes w :=
  mem_image.mpr ⟨v, mem_univ _, rfl⟩

private theorem split_group [DecidableEq α] (w : α → ℤ) (k : ℕ) :
    (positive w k ∪ negative w k) = group w k := by
  classical
  ext v
  simp only [positive, negative, group, mem_union, mem_filter, mem_univ, true_and]
  exact (Int.natAbs_eq_iff).symm

private theorem disjoint_signs (w : α → ℤ) {k : ℕ} (hk : 0 < k) :
    Disjoint (positive w k) (negative w k) := by
  classical
  rw [Finset.disjoint_left]
  intro v hp hn
  simp only [positive, negative, mem_filter, mem_univ, true_and] at hp hn
  omega

theorem card_group (w : α → ℤ) {k : ℕ} (hk : 0 < k) :
    (group w k).card = (positive w k).card + (negative w k).card := by
  classical
  rw [← split_group w k, card_union_of_disjoint (disjoint_signs w hk)]

theorem sum_groups (w : α → ℤ) {R : Type*} [AddCommMonoid R] (f : α → R) :
    ∑ k ∈ magnitudes w, ∑ v ∈ group w k, f v = ∑ v, f v :=
  sum_fiberwise_of_maps_to (fun v _ => mem_magnitudes w v) f

theorem card_groups {m : ℕ} (offset : α ≃ Fin m) (w : α → ℤ) :
    ∑ k ∈ magnitudes w, (group w k).card = m := by
  simpa [Fintype.card_congr offset] using sum_groups w (fun _ => (1 : ℕ))

theorem sum_label_group {m n : ℕ} (offset : α ≃ Fin m) (w : α → ℤ)
    (bal : Balanced n offset w) {k : ℕ} (hk : k ∈ magnitudes w) (hk₀ : 0 < k) :
    ∑ v ∈ group w k, label n offset v = 2 * ∑ v ∈ positive w k, label n offset v := by
  classical
  rw [← split_group w k, sum_union (disjoint_signs w hk₀), ← bal k hk, two_mul]

theorem sum_weight_group (w : α → ℤ) {k : ℕ} (hk : 0 < k) :
    ∑ v ∈ group w k, w v =
      ((positive w k).card - ((negative w k).card : ℤ)) * (k : ℤ) := by
  classical
  rw [← split_group w k, sum_union (disjoint_signs w hk)]
  have hp : ∑ v ∈ positive w k, w v = ∑ _v ∈ positive w k, (k : ℤ) :=
    sum_congr rfl (fun _ hv => (mem_filter.mp hv).2)
  have hn : ∑ v ∈ negative w k, w v = ∑ _v ∈ negative w k, -(k : ℤ) :=
    sum_congr rfl (fun _ hv => (mem_filter.mp hv).2)
  rw [hp, hn]
  simp [sub_eq_add_neg, add_mul]

omit [Fintype α] in
private theorem label_injective {m : ℕ} (n : ℕ) (offset : α ≃ Fin m) :
    Function.Injective (label n offset) := by
  intro a b h
  apply offset.injective
  apply Fin.ext
  unfold label at h
  omega

omit [Fintype α] in
private theorem label_bounds {m : ℕ} (n : ℕ) (offset : α ≃ Fin m) (v : α) :
    n + 1 ≤ label n offset v ∧ label n offset v ≤ n + m := by
  have := (offset v).isLt
  unfold label
  omega

theorem sum_label {m : ℕ} (n : ℕ) (offset : α ≃ Fin m) :
    ∑ v, label n offset v = m * n + (∑ i : Fin m, (i.val + 1)) := by
  rw [show (∑ v, label n offset v) = ∑ i : Fin m, (n + (i.val + 1)) by
    simpa only [label, Nat.add_assoc] using offset.sum_comp (fun i : Fin m => n + (i.val + 1))]
  simp [sum_add_distrib]

theorem sign_cards_pos {m n : ℕ} (offset : α ≃ Fin m) (w : α → ℤ)
    (bal : Balanced n offset w) {k : ℕ} (hk : k ∈ magnitudes w) :
    0 < (positive w k).card ∧ 0 < (negative w k).card := by
  classical
  have someVertex : (group w k).Nonempty := by
    obtain ⟨v, -, hv⟩ := mem_image.mp hk
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have sum_zero (s : Finset α) :
      (∑ v ∈ s, label n offset v) = 0 ↔ s = ∅ := by
    rw [sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    refine ⟨fun h => eq_empty_iff_forall_notMem.mpr (fun v hv => ?_), by simp +contextual⟩
    have := (label_bounds n offset v).1
    have := h v hv
    omega
  have sameEmpty : positive w k = ∅ ↔ negative w k = ∅ := by
    rw [← sum_zero, ← sum_zero, bal k hk]
  by_contra h
  have empty : positive w k = ∅ ∧ negative w k = ∅ := by
    rcases not_and_or.mp h with hp | hn
    · have e := card_eq_zero.mp (Nat.eq_zero_of_not_pos hp)
      exact ⟨e, sameEmpty.mp e⟩
    · have e := card_eq_zero.mp (Nat.eq_zero_of_not_pos hn)
      exact ⟨sameEmpty.mpr e, e⟩
  rw [← split_group w k, empty.1, empty.2] at someVertex
  simp at someVertex

theorem group_card_ge_three {m n : ℕ} (offset : α ≃ Fin m) (w : α → ℤ)
    (bal : Balanced n offset w) {k : ℕ} (hk : k ∈ magnitudes w) (hk₀ : 0 < k) :
    3 ≤ (group w k).card := by
  have ⟨hp, hn⟩ := sign_cards_pos offset w bal hk
  by_contra! h
  have hc := card_group w hk₀
  obtain ⟨a, ha⟩ := card_eq_one.mp (show (positive w k).card = 1 by omega)
  obtain ⟨b, hb⟩ := card_eq_one.mp (show (negative w k).card = 1 by omega)
  have sums := bal k hk
  rw [ha, hb, sum_singleton, sum_singleton] at sums
  have hab := label_injective n offset sums
  subst b
  have ha' : a ∈ positive w k := by simp [ha]
  exact disjoint_left.mp (disjoint_signs w hk₀) ha' (by simp [hb])

omit [Fintype α] in
theorem one_side_lt_three_of_bound {m n : ℕ} (offset : α ≃ Fin m)
    (hm : m < 2 * n + 6) {s t : Finset α}
    (hs : s.card = 1) (heq : ∑ v ∈ s, label n offset v = ∑ v ∈ t, label n offset v) :
    t.card < 3 := by
  classical
  by_contra! ht
  obtain ⟨a, rfl⟩ := card_eq_one.mp hs
  obtain ⟨u, hut, hu⟩ := exists_subset_card_eq ht
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp hu
  have lower := sum_le_sum_of_subset hut (f := label n offset)
  have hsum : label n offset x + (label n offset y + label n offset z) ≤
      ∑ v ∈ t, label n offset v := by
    simpa [hxy, hxz, hyz] using lower
  rw [← heq, sum_singleton] at hsum
  have ha := (label_bounds n offset a).2
  have b₁ := (label_bounds n offset x).1
  have b₂ := (label_bounds n offset y).1
  have b₃ := (label_bounds n offset z).1
  have d₁ : label n offset x ≠ label n offset y := fun h => hxy (label_injective n offset h)
  have d₂ : label n offset x ≠ label n offset z := fun h => hxz (label_injective n offset h)
  have d₃ : label n offset y ≠ label n offset z := fun h => hyz (label_injective n offset h)
  omega

omit [Fintype α] in
private theorem one_side_lt_three {m n : ℕ} (offset : α ≃ Fin m)
    (hm : m ≤ 11) (hn : 3 ≤ n) {s t : Finset α}
    (hs : s.card = 1) (heq : ∑ v ∈ s, label n offset v = ∑ v ∈ t, label n offset v) :
    t.card < 3 :=
  one_side_lt_three_of_bound offset (by omega) hs heq

theorem triple {m n : ℕ} (offset : α ≃ Fin m) (w : α → ℤ)
    (bal : Balanced n offset w) {k : ℕ} (hk : k ∈ magnitudes w) (hk₀ : 0 < k)
    (h3 : (group w k).card = 3) :
    ∃ a b c, a ∈ group w k ∧ b ∈ group w k ∧ c ∈ group w k ∧
      a ≠ b ∧ label n offset a + label n offset b = label n offset c ∧
      ∑ v ∈ group w k, label n offset v = 2 * label n offset c := by
  classical
  have ⟨hp, hn⟩ := sign_cards_pos offset w bal hk
  have hc := card_group w hk₀
  have extract {s t : Finset α} (hs : s.card = 2) (ht : t.card = 1)
      (hunion : s ∪ t = group w k) (hd : Disjoint s t)
      (heq : ∑ v ∈ s, label n offset v = ∑ v ∈ t, label n offset v) :
      ∃ a b c, a ∈ group w k ∧ b ∈ group w k ∧ c ∈ group w k ∧
        a ≠ b ∧ label n offset a + label n offset b = label n offset c ∧
        ∑ v ∈ group w k, label n offset v = 2 * label n offset c := by
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hs
    obtain ⟨c, rfl⟩ := card_eq_one.mp ht
    refine ⟨a, b, c, ?_, ?_, ?_, hab, ?_, ?_⟩
    · rw [← hunion]; simp
    · rw [← hunion]; simp
    · rw [← hunion]; simp
    · simpa [hab] using heq
    · rw [← hunion, sum_union hd, heq, sum_singleton, two_mul]
  by_cases h : (positive w k).card = 2
  · exact extract h (by omega) (split_group w k) (disjoint_signs w hk₀) (bal k hk)
  · exact extract (by omega) (by omega) (by rw [union_comm, split_group])
      (disjoint_signs w hk₀).symm (bal k hk).symm

private theorem weight_cases {m n : ℕ} (offset : α ≃ Fin m) (w : α → ℤ)
    (bal : Balanced n offset w) (hm : m ≤ 11) (hn : 3 ≤ n)
    {k : ℕ} (hk : k ∈ magnitudes w) (hk₀ : 0 < k) :
    ((group w k).card = 4 → ∑ v ∈ group w k, w v = 0) ∧
    (((group w k).card = 3 ∨ (group w k).card = 5) →
      (∑ v ∈ group w k, w v = (k : ℤ)) ∨ (∑ v ∈ group w k, w v = -(k : ℤ))) := by
  have ⟨hp, hn'⟩ := sign_cards_pos offset w bal hk
  have hc := card_group w hk₀
  have noOnePos : (positive w k).card = 1 → (negative w k).card < 3 :=
    fun h => one_side_lt_three offset hm hn h (bal k hk)
  have noOneNeg : (negative w k).card = 1 → (positive w k).card < 3 :=
    fun h => one_side_lt_three offset hm hn h (bal k hk).symm
  rw [sum_weight_group w hk₀]
  constructor
  · intro h
    have e : (positive w k).card = (negative w k).card := by omega
    rw [e, sub_self, zero_mul]
  · intro h
    have e : ((positive w k).card : ℤ) - (negative w k).card = 1 ∨
        ((positive w k).card : ℤ) - (negative w k).card = -1 := by omega
    rcases e with e | e
    · left; rw [e, one_mul]
    · right; rw [e, neg_one_mul]

private theorem ne_of_mem_groups {w : α → ℤ} {i j : ℕ} {a b : α}
    (hij : i ≠ j) (ha : a ∈ group w i) (hb : b ∈ group w j) : a ≠ b := by
  rintro rfl
  exact hij ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

private theorem nine_impossible {n : ℕ} (offset : α ≃ Fin 9) (w : α → ℤ)
    (bal : Balanced n offset w) (hn : 3 ≤ n)
    {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hmags : magnitudes w = {i, j, k})
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k)
    (hi₃ : (group w i).card = 3) (hj₃ : (group w j).card = 3)
    (hk₃ : (group w k).card = 3) : False := by
  obtain ⟨_, _, a, _, _, ha, _, _, sa⟩ := triple offset w bal (by simp [hmags]) hi hi₃
  obtain ⟨_, _, b, _, _, hb, _, _, sb⟩ := triple offset w bal (by simp [hmags]) hj hj₃
  obtain ⟨_, _, c, _, _, hc, _, _, sc⟩ := triple offset w bal (by simp [hmags]) hk hk₃
  have labelTotal := sum_label n offset
  have offsets : (∑ i : Fin 9, (i.val + 1)) = 45 := by decide
  rw [offsets, ← sum_groups w (label n offset), hmags] at labelTotal
  simp [hij, hik, hjk, sa, sb, sc] at labelTotal
  have ha' := (label_bounds n offset a).2
  have hb' := (label_bounds n offset b).2
  have hc' := (label_bounds n offset c).2
  have hab : label n offset a ≠ label n offset b :=
    fun e => ne_of_mem_groups hij ha hb (label_injective n offset e)
  omega

private theorem even_base_order {n : ℕ} (offset : α ≃ Fin 11) (w : α → ℤ)
    (bal : Balanced n offset w) (hpos : ∀ k ∈ magnitudes w, 0 < k) : n % 2 = 0 := by
  have labelTotal := sum_label n offset
  have offsets : (∑ i : Fin 11, (i.val + 1)) = 66 := by decide
  rw [offsets, ← sum_groups w (label n offset)] at labelTotal
  have hsum : (∑ k ∈ magnitudes w, ∑ v ∈ group w k, label n offset v) =
      ∑ k ∈ magnitudes w, 2 * ∑ v ∈ positive w k, label n offset v :=
    sum_congr rfl fun k hk => sum_label_group offset w bal hk (hpos k hk)
  rw [hsum, ← mul_sum] at labelTotal
  omega

private theorem two_triples_base_lt_six {n : ℕ} (offset : α ≃ Fin 11) (w : α → ℤ)
    (bal : Balanced n offset w) {i j : ℕ} (hij : i ≠ j)
    (hi : i ∈ magnitudes w) (hj : j ∈ magnitudes w) (hi₀ : 0 < i) (hj₀ : 0 < j)
    (hi₃ : (group w i).card = 3) (hj₃ : (group w j).card = 3) : n < 6 := by
  obtain ⟨a, b, c, ha, hb, hc, hab, hs₁, _⟩ := triple offset w bal hi hi₀ hi₃
  obtain ⟨d, e, f, hd, he, hf, hde, hs₂, _⟩ := triple offset w bal hj hj₀ hj₃
  have distinct {v u : α} (h : v ≠ u) : (offset v).val ≠ (offset u).val :=
    fun eq => h (offset.injective (Fin.ext eq))
  have hab' := distinct hab
  have hde' := distinct hde
  have had := distinct (ne_of_mem_groups hij ha hd)
  have hae := distinct (ne_of_mem_groups hij ha he)
  have hbd := distinct (ne_of_mem_groups hij hb hd)
  have hbe := distinct (ne_of_mem_groups hij hb he)
  have hcf := distinct (ne_of_mem_groups hij hc hf)
  have hc' := (offset c).isLt
  have hf' := (offset f).isLt
  simp only [label] at hs₁ hs₂
  -- At n ≥ 6 the two pairs of one-based offsets have sum at most 5.
  -- The only disjoint pairs then have the same sum and force c = f.
  omega

private theorem small_magnitude_sets {i j k : ℕ}
    (hi : 0 < i) (hj : 0 < j) (hk : 0 < k) (hi₄ : i ≤ 4) (hj₄ : j ≤ 4) (hk₄ : k ≤ 4)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (x y z : ℤ) (hx : x = (i : ℤ) ∨ x = -(i : ℤ))
    (hy : y = (j : ℤ) ∨ y = -(j : ℤ)) (hz : z = (k : ℤ) ∨ z = -(k : ℤ))
    (hsum : x + y + z = 0) :
    ({i,j,k} : Finset ℕ) = {1,2,3} ∨ ({i,j,k} : Finset ℕ) = {1,3,4} := by
  interval_cases i <;> interval_cases j <;> interval_cases k <;>
    first | omega | (left; decide) | (right; decide)

private theorem groupSizes_eq {w : α → ℤ} {i j k : ℕ}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hmags : magnitudes w = {i, j, k})
    (hi : (group w i).card = 3) (hj : (group w j).card = 3) (hk : (group w k).card = 5) :
    groupSizes w = {3, 3, 5} := by
  simp [groupSizes, hmags, Finset.insert_val, hij, hik, hjk, hi, hj, hk]

/-- The arithmetic reduction only uses the interval of labels, the balance at
each attachment node, and the vanishing sum of the internal weights. -/
private theorem short_of_weight_balance {m n : ℕ} (offset : α ≃ Fin m) (w : α → ℤ)
    (fits : ∀ v, 0 < (w v).natAbs ∧ (w v).natAbs ≤ n)
    (bal : Balanced n offset w) (three : (magnitudes w).card = 3)
    (sum_zero : ∑ v, w v = 0) (short : m ≤ 11) :
    m = 11 ∧ n = 4 ∧ (magnitudes w = {1, 2, 3} ∨ magnitudes w = {1, 3, 4}) ∧
      groupSizes w = {3, 3, 5} := by
  have bound : ∀ k ∈ magnitudes w, 0 < k ∧ k ≤ n := by
    intro k hk
    obtain ⟨v, -, rfl⟩ := mem_image.mp hk
    exact fits v
  have hn : 3 ≤ n := by
    have subset : magnitudes w ⊆ Icc 1 n := by
      intro k hk
      exact mem_Icc.mpr (bound k hk)
    have h := card_le_card subset
    simpa [three] using h
  obtain ⟨a, b, c, hab, hac, hbc, hmags⟩ := card_eq_three.mp three
  have entries {i j k : ℕ} (hmags : magnitudes w = {i, j, k}) :
      i ∈ magnitudes w ∧ j ∈ magnitudes w ∧ k ∈ magnitudes w := by
    rw [hmags]
    simp
  have sum_cards (i j k : ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hmags : magnitudes w = {i, j, k}) :
      (group w i).card + (group w j).card + (group w k).card = m := by
    simpa [hmags, hij, hik, hjk, add_assoc] using card_groups offset w
  have total_weights (i j k : ℕ) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hmags : magnitudes w = {i, j, k}) :
      (∑ v ∈ group w i, w v) + (∑ v ∈ group w j, w v) +
        (∑ v ∈ group w k, w v) = 0 := by
    simpa [hmags, hij, hik, hjk, add_assoc, sum_zero] using sum_groups w w
  have rearrange {i j k : ℕ} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
      (hmag : magnitudes w = {i, j, k})
      (hi₃ : (group w i).card = 3) (hj₃ : (group w j).card = 3)
      (hk₅ : (group w k).card = 5) :
      m = 11 ∧ n = 4 ∧ (magnitudes w = {1, 2, 3} ∨ magnitudes w = {1, 3, 4}) ∧
        groupSizes w = {3, 3, 5} := by
    have hM : m = 11 := by
      have h := sum_cards i j k hij hik hjk hmag
      omega
    subst m
    obtain ⟨hi, hj, hk⟩ := entries hmag
    obtain ⟨hi₀, hib⟩ := bound i hi
    obtain ⟨hj₀, hjb⟩ := bound j hj
    obtain ⟨hk₀, hkb⟩ := bound k hk
    have parity := even_base_order offset w bal (fun t ht => (bound t ht).1)
    have upper := two_triples_base_lt_six offset w bal hij hi hj hi₀ hj₀ hi₃ hj₃
    have hN : n = 4 := by omega
    subst n
    have hiw := (weight_cases offset w bal short hn hi hi₀).2 (Or.inl hi₃)
    have hjw := (weight_cases offset w bal short hn hj hj₀).2 (Or.inl hj₃)
    have hkw := (weight_cases offset w bal short hn hk hk₀).2 (Or.inr hk₅)
    refine ⟨rfl, rfl, ?_, groupSizes_eq hij hik hjk hmag hi₃ hj₃ hk₅⟩
    rw [hmag]
    exact small_magnitude_sets hi₀ hj₀ hk₀ hib hjb hkb hij hik hjk _ _ _ hiw hjw hkw
      (total_weights i j k hij hik hjk hmag)
  obtain ⟨ha, hb, hc⟩ := entries hmags
  have ha₀ := (bound a ha).1
  have hb₀ := (bound b hb).1
  have hc₀ := (bound c hc).1
  have ha₃ := group_card_ge_three offset w bal ha ha₀
  have hb₃ := group_card_ge_three offset w bal hb hb₀
  have hc₃ := group_card_ge_three offset w bal hc hc₀
  have hcards := sum_cards a b c hab hac hbc hmags
  by_cases ha₅ : (group w a).card = 5
  · exact rearrange hbc hab.symm hac.symm
      (by rw [hmags]; ext k; simp [or_left_comm, or_comm])
      (by omega) (by omega) ha₅
  by_cases hb₅ : (group w b).card = 5
  · exact rearrange hac hab hbc.symm
      (by rw [hmags]; ext k; simp [or_comm])
      (by omega) (by omega) hb₅
  by_cases hc₅ : (group w c).card = 5
  · exact rearrange hab hac hbc hmags (by omega) (by omega) hc₅
  exfalso
  by_cases h9 : m = 9
  · cases h9
    exact nine_impossible offset w bal hn hab hac hbc hmags ha₀ hb₀ hc₀
      (by omega) (by omega) (by omega)
  have hweight := total_weights a b c hab hac hbc hmags
  have signA := weight_cases offset w bal short hn ha ha₀
  have signB := weight_cases offset w bal short hn hb hb₀
  have signC := weight_cases offset w bal short hn hc hc₀
  have cases {g : ℕ} {k : ℕ} {x : ℤ} (h3 : 3 ≤ g) (h5 : g ≠ 5) (hle : g ≤ 5)
      (h4 : g = 4 → x = 0) (hodd : (g = 3 ∨ g = 5) → x = (k : ℤ) ∨ x = -(k : ℤ)) :
      (g = 4 ∧ x = 0) ∨ (g = 3 ∧ (x = (k : ℤ) ∨ x = -(k : ℤ))) := by
    by_cases h : g = 4
    · exact Or.inl ⟨h, h4 h⟩
    · have e : g = 3 := by omega
      exact Or.inr ⟨e, hodd (Or.inl e)⟩
  have caseA := cases ha₃ ha₅ (by omega) signA.1 signA.2
  have caseB := cases hb₃ hb₅ (by omega) signB.1 signB.2
  have caseC := cases hc₃ hc₅ (by omega) signC.1 signC.2
  omega

/-- The unshifted weighted sum attaches once at each ornament vertex. The
attachment label is its positive, in-range weight magnitude. The image has
exactly three elements and each of its base nodes receives net weight zero. -/
def ThreeAttachments {m : ℕ} (n : ℕ) (offset : α ≃ Fin m) (w : α → ℤ) : Prop :=
  (∀ v, 0 < (w v).natAbs ∧ (w v).natAbs ≤ n) ∧
    Balanced n offset w ∧ (magnitudes w).card = 3

/-- Incoming minus outgoing label contributions of the new arcs at base label `k`. -/
def baseContribution {m : ℕ} (n : ℕ) (offset : α ≃ Fin m) (w : α → ℤ) (k : ℕ) : ℤ :=
  ((∑ v ∈ positive w k, label n offset v : ℕ) : ℤ) -
    ((∑ v ∈ negative w k, label n offset v : ℕ) : ℤ)

theorem balanced_iff_baseContribution_zero {m n : ℕ} (offset : α ≃ Fin m) (w : α → ℤ) :
    Balanced n offset w ↔ ∀ k, baseContribution n offset w k = 0 := by
  classical
  have absent {k : ℕ} (hk : k ∉ magnitudes w) (v : α) : v ∉ group w k := by
    intro hv
    have eq := (mem_filter.mp hv).2
    exact hk (eq ▸ mem_magnitudes w v)
  constructor
  · intro bal k
    by_cases hk : k ∈ magnitudes w
    · simp [baseContribution, bal k hk]
    · have h := absent hk
      rw [← split_group] at h
      have hp : positive w k = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun v hv => h v (mem_union_left _ hv))
      have hn : negative w k = ∅ :=
        eq_empty_iff_forall_notMem.mpr (fun v hv => h v (mem_union_right _ hv))
      simp [baseContribution, hp, hn]
  · intro zero k _
    have h := sub_eq_zero.mp (zero k)
    exact_mod_cast h

/-- A cyclic order is read by position. Its offsets are zero-based in Lean, so
adding one to both neighbor offsets, or shifting both by the base order, cancels
from the difference. -/
def cycleWeight {L m : ℕ} (offset : Fin L → Fin m) (i : Fin L) : ℤ :=
  ((offset ((finRotate L).symm i)).val : ℤ) - (offset (finRotate L i)).val

/-- The rows of the bijection are the disjoint cycles of a common length. -/
def rowWeight {p L : ℕ} (offset : Fin p × Fin L ≃ Fin (p * L)) (v : Fin p × Fin L) : ℤ :=
  cycleWeight (fun i => offset (v.1, i)) v.2

private theorem cycleWeight_sum {L m : ℕ} (offset : Fin L → Fin m) :
    ∑ i, cycleWeight offset i = 0 := by
  have prev := (finRotate L).symm.sum_comp (fun i => ((offset i).val : ℤ))
  have next := Equiv.sum_comp (finRotate L) (fun i => ((offset i).val : ℤ))
  unfold cycleWeight
  rw [sum_sub_distrib, prev, next, sub_self]

theorem rowWeight_sum {p L : ℕ} (offset : Fin p × Fin L ≃ Fin (p * L)) :
    ∑ v, rowWeight offset v = 0 := by
  rw [Fintype.sum_prod_type]
  simp only [rowWeight, cycleWeight_sum, sum_const_zero]

private theorem rotate_prev_ne_next {L : ℕ} (hL : 3 ≤ L) (i : Fin L) :
    (finRotate L).symm i ≠ finRotate L i := by
  let : NeZero L := ⟨by omega⟩
  intro h
  have e : finRotate L (finRotate L i) = i := by
    rw [← h, Equiv.apply_symm_apply]
  rw [finRotate_apply, finRotate_apply, add_assoc] at e
  have zero : (1 : Fin L) + 1 = 0 := add_left_cancel (e.trans (add_zero i).symm)
  have val := congrArg Fin.val zero
  change ((1 : Fin L) + 1).val = (0 : Fin L).val at val
  rw [Fin.val_add, Fin.val_one', Nat.mod_eq_of_lt (show 1 < L by omega), Fin.val_zero,
    Nat.mod_eq_of_lt (show 1 + 1 < L by omega)] at val
  omega

private theorem cycleWeight_nonzero {L m : ℕ} {offset : Fin L → Fin m}
    (hinj : Function.Injective offset) (hL : 3 ≤ L) (i : Fin L) :
    0 < (cycleWeight offset i).natAbs := by
  by_contra! h
  have hz : cycleWeight offset i = 0 := Int.natAbs_eq_zero.mp (by omega)
  have he := sub_eq_zero.mp hz
  exact rotate_prev_ne_next hL i (hinj (Fin.ext (by exact_mod_cast he)))

/-- An offset bijection for equally long directed cycles, with the unshifted
attachment conditions taken at base order `n`. -/
def IsCycleOrnament (n p L : ℕ) : Prop :=
  3 ≤ L ∧ ∃ offset : Fin p × Fin L ≃ Fin (p * L),
    ThreeAttachments n offset (rowWeight offset)

private theorem single_row (i : Fin 11) :
    (finProdFinEquiv (m := 1) (n := 11)).symm i = ((0 : Fin 1), i) := by
  apply finProdFinEquiv.injective
  rw [Equiv.apply_symm_apply]
  norm_num [finProdFinEquiv]

private theorem collapse_short (offset : Fin 1 × Fin 11 ≃ Fin 11)
    (bal : Balanced 4 offset (rowWeight offset))
    (mags : magnitudes (rowWeight offset) = {1, 2, 3} ∨
      magnitudes (rowWeight offset) = {1, 3, 4}) :
    ∃ e : Fin 11 ≃ Fin 11, Balanced 4 e (cycleWeight e) ∧
      (magnitudes (cycleWeight e) = {1, 2, 3} ∨ magnitudes (cycleWeight e) = {1, 3, 4}) := by
  let t : Fin 11 ≃ Fin 1 × Fin 11 := (finProdFinEquiv (m := 1) (n := 11)).symm
  let e := t.trans offset
  have ht (i : Fin 11) : t i = ((0 : Fin 1), i) := single_row i
  have hw (i : Fin 11) : rowWeight offset (t i) = cycleWeight e i := by
    simp only [e, rowWeight, cycleWeight, Equiv.trans_apply, ht]
  have hm : magnitudes (cycleWeight e) = magnitudes (rowWeight offset) := by
    ext k
    simp only [magnitudes, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨t i, (congrArg Int.natAbs (hw i)).trans hi⟩
    · rintro ⟨v, hv⟩
      exact ⟨t.symm v, by rw [← hw, Equiv.apply_symm_apply, hv]⟩
  refine ⟨e, ?_, hm ▸ mags⟩
  intro k hk
  have transfer (a : ℤ) :
      (∑ i : Fin 11, if cycleWeight e i = a then label 4 e i else 0) =
        ∑ v : Fin 1 × Fin 11, if rowWeight offset v = a then label 4 offset v else 0 := by
    simpa only [hw, label, e, Equiv.trans_apply] using
      t.sum_comp (fun v => if rowWeight offset v = a then label 4 offset v else 0)
  simpa only [positive, negative, sum_filter, transfer] using bal k (hm ▸ hk)

private theorem short_cycle_ornament {n p L : ℕ} (ornament : IsCycleOrnament n p L)
    (short : p * L ≤ 11) :
    ∃ offset : Fin 11 ≃ Fin 11, Balanced 4 offset (cycleWeight offset) ∧
      (magnitudes (cycleWeight offset) = {1, 2, 3} ∨
        magnitudes (cycleWeight offset) = {1, 3, 4}) := by
  obtain ⟨hL, offset, fits, bal, three⟩ := ornament
  have ⟨total, base, mags, _⟩ :=
    short_of_weight_balance offset (rowWeight offset) fits bal three (rowWeight_sum offset) short
  have hp : p = 1 := by
    have prime : Nat.Prime 11 := by decide
    rcases prime.eq_one_or_self_of_dvd p ⟨L, total.symm⟩ with hp | hp
    · exact hp
    · simp only [hp] at total
      omega
  have hlength : L = 11 := by simpa [hp] using total
  subst p L n
  exact collapse_short offset bal mags

private def oneOffset : Fin 1 × Fin 12 ≃ Fin (1 * 12) where
  toFun v := (![0, 1, 2, 4, 7, 9, 10, 11, 5, 8, 3, 6] : Fin 12 → Fin 12) v.2
  invFun i := (0, ![0, 1, 2, 10, 3, 8, 11, 4, 9, 5, 6, 7] i)
  left_inv := by decide
  right_inv := by decide

private def twoOffset : Fin 2 × Fin 6 ≃ Fin (2 * 6) where
  toFun v := (![![0, 2, 4, 5, 3, 1], ![6, 7, 9, 11, 10, 8]] :
    Fin 2 → Fin 6 → Fin 12) v.1 v.2
  invFun := ![(0, 0), (0, 5), (0, 1), (0, 4), (0, 2), (0, 3),
    (1, 0), (1, 1), (1, 5), (1, 2), (1, 4), (1, 3)]
  left_inv := by decide
  right_inv := by decide

def threeOffset : Fin 3 × Fin 4 ≃ Fin (3 * 4) where
  toFun v := (![![0, 2, 1, 3], ![4, 9, 6, 11], ![7, 5, 10, 8]] :
    Fin 3 → Fin 4 → Fin 12) v.1 v.2
  invFun := ![(0, 0), (0, 2), (0, 1), (0, 3), (1, 0), (2, 1),
    (1, 2), (2, 0), (2, 3), (1, 1), (2, 2), (1, 3)]
  left_inv := by decide
  right_inv := by decide

private theorem one_ornament : IsCycleOrnament 5 1 12 := by
  refine ⟨by decide, oneOffset, by decide, ?_, by decide⟩
  intro k hk
  rw [show magnitudes (rowWeight oneOffset) = {2, 3, 5} by decide] at hk
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> decide

private theorem two_ornament : IsCycleOrnament 4 2 6 := by
  refine ⟨by decide, twoOffset, by decide, ?_, by decide⟩
  intro k hk
  rw [show magnitudes (rowWeight twoOffset) = {1, 3, 4} by decide] at hk
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> decide

private theorem three_ornament : IsCycleOrnament 3 3 4 := by
  refine ⟨by decide, threeOffset, by decide, ?_, by decide⟩
  intro k hk
  rw [show magnitudes (rowWeight threeOffset) = {1, 2, 3} by decide] at hk
  simp only [mem_insert, mem_singleton] at hk
  rcases hk with rfl | rfl | rfl <;> decide

private def cycleOffsets (e : Fin 11 ≃ Fin 11) : List ℕ :=
  List.ofFn (label 0 e)

private theorem cycleOffsets_perm (e : Fin 11 ≃ Fin 11) :
    (cycleOffsets e).Perm (List.range' 1 11) := by
  have hp := Equiv.Perm.ofFn_comp_perm e (fun i : Fin 11 => i.val + 1)
  have hlabel : label 0 e = (fun i : Fin 11 => i.val + 1) ∘ e := by
    funext i
    simp [label]
  simpa only [cycleOffsets, hlabel,
    show (List.ofFn fun i : Fin 11 => i.val + 1) = List.range' 1 11 from rfl] using hp

private theorem cycleOffsets_weights (e : Fin 11 ≃ Fin 11) :
    FiniteSearch.weights (cycleOffsets e) =
      List.ofFn (fun i => (label 0 e (finRotate 11 i), cycleWeight e (finRotate 11 i))) := by
  have weights_ofFn (f : Fin 11 → ℕ) :
      FiniteSearch.weights (List.ofFn f) = List.ofFn (fun i : Fin 11 =>
        (f (finRotate 11 i), (f i : ℤ) - f (finRotate 11 (finRotate 11 i)))) := by
    rfl
  rw [cycleOffsets, weights_ofFn]
  congr 1
  funext i
  simp only [cycleWeight, Equiv.symm_apply_apply, label, Nat.zero_add, Nat.cast_add,
    Nat.cast_one, Prod.mk.injEq, true_and]
  omega

private theorem cycleOffsets_signedSum (e : Fin 11 ≃ Fin 11) (k : ℕ) (hk : 0 < k) :
    FiniteSearch.signedSum (cycleOffsets e) k = baseContribution 4 e (cycleWeight e) k := by
  classical
  rw [FiniteSearch.signedSum, cycleOffsets_weights, List.map_ofFn, List.sum_ofFn]
  simp only [Function.comp_apply]
  rw [Equiv.sum_comp (finRotate 11) (fun i =>
    if (cycleWeight e i).natAbs = k then (cycleWeight e i).sign * (4 + (label 0 e i : ℤ))
    else 0)]
  simp only [baseContribution, positive, negative, Nat.cast_sum, sum_filter, Nat.cast_ite,
    Nat.cast_zero, ← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  have hlabel : (4 : ℤ) + label 0 e i = (label 4 e i : ℤ) := by
    simp [label, Nat.cast_add, add_assoc]
  rw [hlabel]
  have hne : (k : ℤ) ≠ -(k : ℤ) := by omega
  by_cases h : (cycleWeight e i).natAbs = k
  · rcases Int.natAbs_eq_iff.mp h with hp | hn
    · have hs : Int.sign (k : ℤ) = 1 := Int.sign_eq_one_of_pos (by omega)
      simp [hp, hne, hs]
    · have hs : Int.sign (-(k : ℤ)) = -1 := Int.sign_eq_neg_one_of_neg (by omega)
      simp [hn, Ne.symm hne, hs]
  · have hp : cycleWeight e i ≠ k := fun he => h (Int.natAbs_eq_iff.mpr (Or.inl he))
    have hn : cycleWeight e i ≠ -(k : ℤ) := fun he => h (Int.natAbs_eq_iff.mpr (Or.inr he))
    simp [h, hp, hn]

private theorem reject_short_cycle (e : Fin 11 ≃ Fin 11) (bal : Balanced 4 e (cycleWeight e))
    (mags : magnitudes (cycleWeight e) = {1, 2, 3} ∨
      magnitudes (cycleWeight e) = {1, 3, 4}) : False := by
  have reject (allowed : List ℕ)
      (heq : allowed.toFinset = magnitudes (cycleWeight e))
      (hallowed : allowed = [1, 2, 3] ∨ allowed = [1, 3, 4]) : False := by
    obtain ⟨k, hk, hn⟩ := FiniteSearch.exists_nonzero_signedSum (cycleOffsets e) allowed
      (cycleOffsets_perm e) hallowed (by
        rw [cycleOffsets_weights]
        intro x hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact List.mem_toFinset.mp (heq ▸ mem_magnitudes (cycleWeight e) (finRotate 11 i)))
    have hk₀ : 0 < k := by
      rcases hallowed with rfl | rfl <;> simp at hk <;> omega
    exact hn ((cycleOffsets_signedSum e k hk₀).trans
      ((balanced_iff_baseContribution_zero e (cycleWeight e)).mp bal k))
  rcases mags with h | h
  · exact reject [1, 2, 3] h.symm (Or.inl rfl)
  · exact reject [1, 3, 4] h.symm (Or.inr rfl)

private theorem ornament_total_lower {n p L : ℕ} (h : IsCycleOrnament n p L) :
    12 ≤ p * L := by
  by_contra! hshort
  obtain ⟨e, hbal, hmags⟩ := short_cycle_ornament h (by omega)
  exact reject_short_cycle e hbal hmags

open AceskaLortRippergerSparsest14

def oneBased {p L : ℕ} (e : WeightedSum.Positions p L ≃ Fin (p * L))
    (x : WeightedSum.Positions p L) : ℤ :=
  (e x).val + 1

private theorem oneBased_consecutive {p L : ℕ}
    (e : WeightedSum.Positions p L ≃ Fin (p * L)) :
    IsConsecutiveLabeling (oneBased e) := by
  have hb (x : WeightedSum.Positions p L) := (e x).isLt
  have ec : Fintype.card (WeightedSum.Positions p L) = p * L := by
    simp [WeightedSum.Positions]
  refine ⟨?_, ?_, ?_⟩
  · intro x _
    rw [Set.mem_Icc, ec]
    specialize hb x
    unfold oneBased
    omega
  · intro x _ y _ h
    apply e.injective
    apply Fin.ext
    unfold oneBased at h
    omega
  · intro a ha
    rw [Set.mem_Icc, ec] at ha
    let i : Fin (p * L) := ⟨(a - 1).toNat, by omega⟩
    refine ⟨e.symm i, Set.mem_univ _, ?_⟩
    rw [oneBased, Equiv.apply_symm_apply]
    change ((a - 1).toNat : ℤ) + 1 = a
    omega

theorem exists_oneBased {p L : ℕ} {o : WeightedSum.Positions p L → ℤ}
    (ho : IsConsecutiveLabeling o) :
    ∃ e : WeightedSum.Positions p L ≃ Fin (p * L), oneBased e = o := by
  have hb (x : WeightedSum.Positions p L) : 1 ≤ o x ∧ o x ≤ (p * L : ℕ) := by
    simpa [WeightedSum.Positions] using ho.mapsTo (Set.mem_univ x)
  let f (x : WeightedSum.Positions p L) : Fin (p * L) :=
    ⟨(o x - 1).toNat, by have := hb x; omega⟩
  have hf (x : WeightedSum.Positions p L) : ((f x).val : ℤ) + 1 = o x := by
    have := hb x
    change ((o x - 1).toNat : ℤ) + 1 = o x
    omega
  have hbijection : Function.Bijective f := by
    constructor
    · intro x y h
      apply ho.injOn (Set.mem_univ x) (Set.mem_univ y)
      rw [← hf x, ← hf y, h]
    · intro i
      have ha : (i.val : ℤ) + 1 ∈ Set.Icc 1 (Fintype.card (WeightedSum.Positions p L) : ℤ) := by
        simp only [Set.mem_Icc, WeightedSum.Positions, Fintype.card_prod, Fintype.card_fin]
        have := i.isLt
        omega
      obtain ⟨x, _, hx⟩ := ho.surjOn ha
      refine ⟨x, Fin.ext ?_⟩
      have h := (hf x).trans hx
      omega
  exact ⟨Equiv.ofBijective f hbijection, funext hf⟩

theorem cycleLabelAt_iff {s p L : ℕ} [NeZero L] (hL : 3 ≤ L) (n : ℕ)
    (e : WeightedSum.Positions p L ≃ Fin (p * L)) :
    WeightedSum.CycleLabelAt s n (oneBased e) ↔
      (∀ v, 0 < (rowWeight e v).natAbs ∧ (rowWeight e v).natAbs ≤ n) ∧
        Balanced n e (rowWeight e) ∧ (magnitudes (rowWeight e)).card = s := by
  have hw (x : WeightedSum.Positions p L) :
      WeightedSum.cycleWeight (oneBased e) x = rowWeight e x := by
    simp only [WeightedSum.cycleWeight, WeightedSum.prev, WeightedSum.next, oneBased, rowWeight,
      cycleWeight, finRotate_apply, finRotate_symm_apply]
    omega
  have hpos (x : WeightedSum.Positions p L) : 0 < (rowWeight e x).natAbs :=
    cycleWeight_nonzero (fun _ _ h => congrArg Prod.snd (e.injective h)) hL x.2
  let castNat : ℕ ↪ ℤ := ⟨fun k => (k : ℤ), fun _ _ h => Int.ofNat_inj.mp h⟩
  have castNat_apply (k : ℕ) : castNat k = (k : ℤ) := rfl
  have hm : WeightedSum.magnitudes (oneBased e) = (magnitudes (rowWeight e)).map castNat := by
    ext a
    rw [WeightedSum.mem_magnitudes, mem_map]
    constructor
    · rintro ⟨_, x, hx⟩
      exact ⟨(rowWeight e x).natAbs, mem_magnitudes _ _, by
        simpa only [castNat_apply, Int.natCast_natAbs, hw] using hx⟩
    · rintro ⟨k, hk, rfl⟩
      obtain ⟨x, _, rfl⟩ := mem_image.mp hk
      refine ⟨?_, x, ?_⟩
      · have := hpos x
        simp only [castNat_apply]
        omega
      · simp [castNat_apply, hw]
  have hs (k : ℕ) :
      (WeightedSum.sideSum n (oneBased e) (k : ℤ) =
        WeightedSum.sideSum n (oneBased e) (-(k : ℤ))) ↔
      (∑ v ∈ positive (rowWeight e) k, label n e v) =
        ∑ v ∈ negative (rowWeight e) k, label n e v := by
    simp only [WeightedSum.sideSum, WeightedSum.signedOffsets, hw]
    have hlabel (v : WeightedSum.Positions p L) :
        WeightedSum.shiftedLabels n (oneBased e) v = (label n e v : ℤ) := by
      simp [WeightedSum.shiftedLabels, oneBased, label, Nat.cast_add, add_assoc]
    simp only [hlabel, positive, negative, ← Nat.cast_sum, Int.natCast_inj]
  rw [WeightedSum.CycleLabelAt, hm, card_map]
  constructor
  · rintro ⟨_, hc, h⟩
    refine ⟨fun x => ⟨hpos x, ?_⟩, fun k hk => ?_, hc⟩
    · have hle := (h _ (mem_map.mpr ⟨_, mem_magnitudes _ x, rfl⟩)).1
      rw [castNat_apply] at hle
      exact_mod_cast hle
    · exact (hs k).mp (h _ (mem_map.mpr ⟨_, hk, rfl⟩)).2
  · rintro ⟨hf, hb, hc⟩
    refine ⟨oneBased_consecutive e, hc, ?_⟩
    intro a ha
    obtain ⟨k, hk, rfl⟩ := mem_map.mp ha
    obtain ⟨x, _, hx⟩ := mem_image.mp hk
    refine ⟨?_, (hs k).mpr (hb k hk)⟩
    rw [castNat_apply]
    exact_mod_cast (hx ▸ (hf x).2)

private theorem cycleLabel_iff {p L : ℕ} [NeZero L] (hL : 3 ≤ L) (n : ℕ)
    (e : WeightedSum.Positions p L ≃ Fin (p * L)) :
    WeightedSum.CycleLabel n (oneBased e) ↔ ThreeAttachments n e (rowWeight e) :=
  cycleLabelAt_iff hL n e

/-- An edgeless base has its standard consecutive DDM labeling. -/
theorem edgeless_ddm (n : ℕ) :
    IsDDMLabeling (⊥ : Digraph (Fin n)) (fun i => (i.val : ℤ) + 1) := by
  refine ⟨⟨?_, ?_, ?_⟩, 0, ?_⟩
  · intro i _
    have := i.isLt
    simp only [Fintype.card_fin, Set.mem_Icc]
    omega
  · intro i _ j _ hij
    apply Fin.ext
    dsimp at hij
    omega
  · intro a ha
    simp only [Fintype.card_fin, Set.mem_Icc] at ha
    refine ⟨⟨(a - 1).toNat, by omega⟩, Set.mem_univ _, ?_⟩
    dsimp
    omega
  · intro i
    simp [weight]

/-- Common cycle lengths admitting the unshifted weighted sum on an oriented
DDM base with exactly three incident base vertices. -/
def threeNodeLengths (p : ℕ) : Set ℕ :=
  { L | ∃ hL : 3 ≤ L, letI : NeZero L := ⟨by omega⟩
    ∃ (V : Type) (_ : Fintype V) (G : Digraph V) (g : V → ℤ)
      (h : WeightedSum.Positions p L → ℤ),
      Std.Asymm G.Adj ∧ IsDDMLabeling G g ∧
        WeightedSum.UnshiftedAttachment 3 G g (WeightedSum.cycles p L) h }

theorem mem_threeNodeLengths_iff {p L : ℕ} :
    L ∈ threeNodeLengths p ↔ ∃ n, IsCycleOrnament n p L := by
  constructor
  · rintro ⟨hL, V, _, G, g, h, hG, hg, ha⟩
    have : NeZero L := ⟨by omega⟩
    obtain ⟨o, ho⟩ :=
      (WeightedSum.exists_cycleLabel_iff_attachment hL hG hg).mpr ⟨h, ha⟩
    obtain ⟨e, rfl⟩ := exists_oneBased ho.1
    have ht := (cycleLabel_iff hL _ e).mp ho
    exact ⟨Fintype.card V, hL, e, ht⟩
  · rintro ⟨n, hL, e, he⟩
    have : NeZero L := ⟨by omega⟩
    let G : Digraph (Fin n) := ⊥
    let g (i : Fin n) : ℤ := i.val + 1
    have hg : IsDDMLabeling G g := edgeless_ddm n
    have hl := (cycleLabel_iff hL n e).mpr he
    have hl' : WeightedSum.CycleLabel (Fintype.card (Fin n)) (oneBased e) := by simpa using hl
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    obtain ⟨h, hh⟩ := (WeightedSum.exists_cycleLabel_iff_attachment hL hG hg).mp ⟨_, hl'⟩
    exact ⟨hL, Fin n, inferInstance, G, g, h, hG, hg, hh⟩

/-- One, two and three directed cycles require common lengths twelve, six and
four, respectively, for a three-node ornament under the unshifted weighted sum. -/
theorem threeNode_minimum_lengths :
    let lengths := fun p => threeNodeLengths p
    IsLeast (lengths 1) 12 ∧ IsLeast (lengths 2) 6 ∧ IsLeast (lengths 3) 4 := by
  have lower {p L : ℕ} (h : L ∈ threeNodeLengths p) : 12 ≤ p * L := by
    obtain ⟨n, hn⟩ := mem_threeNodeLengths_iff.mp h
    exact ornament_total_lower hn
  refine ⟨⟨mem_threeNodeLengths_iff.mpr ⟨5, one_ornament⟩, ?_⟩,
    ⟨mem_threeNodeLengths_iff.mpr ⟨4, two_ornament⟩, ?_⟩,
    ⟨mem_threeNodeLengths_iff.mpr ⟨3, three_ornament⟩, ?_⟩⟩ <;>
    intro L hL <;> have := lower hL <;> omega

namespace LabelData

export DDMOGThreeNodeOrnaments (label_injective)

end LabelData

end D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments
