/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeTwoCycles
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: none
   digest: The base order and sign counts forced by five balanced classes on sixteen labels. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies

/-! The order of any base supporting two directed octagons in the
five-attachment case of Question 1.10 of arXiv:2611.10196v1. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeTwoCycles

open DDMOGThreeNodeOrnaments
open DDMOGThreeNodeOrnaments.OrnamentBlocks
open AceskaLortRippergerSparsest14

private theorem sides_subset {α : Type*} [Fintype α] (w : α → ℤ) (k : ℕ) :
    positive w k ⊆ group w k ∧ negative w k ⊆ group w k := by
  constructor
  · intro v hv
    simp only [positive, mem_filter, mem_univ, true_and] at hv
    simp [group, hv]
  · intro v hv
    simp only [negative, mem_filter, mem_univ, true_and] at hv
    simp [group, hv]

private theorem disjoint_groups {α : Type*} [Fintype α] (w : α → ℤ)
    {s : Finset ℕ} {f : ℕ → Finset α} (hf : ∀ k ∈ s, f k ⊆ group w k) :
    (s : Set ℕ).PairwiseDisjoint f := by
  intro i hi j hj hne
  apply Finset.disjoint_left.mpr
  intro v hvi hvj
  exact hne ((mem_filter.mp (hf i hi hvi)).2.symm.trans (mem_filter.mp (hf j hj hvj)).2)

private theorem sum_labels_on {α : Type*} (e : α ≃ Fin 16) (n : ℕ) (s : Finset α) :
    ∑ v ∈ s, label n e v = s.card * n + ∑ i ∈ s.map e.toEmbedding, (i.val + 1) := by
  rw [sum_map]
  simp [label, Nat.add_assoc, sum_add_distrib]

private theorem offset_sum_lower (s : Finset (Fin 16)) (hs : s.card = 8) :
    36 ≤ ∑ i ∈ s, (i.val + 1) := by
  have total : (∑ i : Fin 16, (7 - i.val)) = 28 := by decide
  have bound := sum_le_sum_of_subset (f := fun i : Fin 16 => 7 - i.val) (subset_univ s)
  rw [total] at bound
  have h := sum_le_sum (s := s) (f := fun _ => 8)
    (g := fun i => (i.val + 1) + (7 - i.val)) fun _ _ => by omega
  rw [sum_add_distrib] at h
  simp [hs] at h
  omega

private theorem offset_sum_upper (s : Finset (Fin 16)) (k : ℕ) (hs : s.card = k) :
    (∑ i ∈ s, (i.val + 1)) ≤ k * (17 - k) + ∑ i : Fin 16, (i.val + 1 - (17 - k)) := by
  calc
    _ ≤ ∑ i ∈ s, ((17 - k) + (i.val + 1 - (17 - k))) :=
      sum_le_sum (fun _ _ => by omega)
    _ = k * (17 - k) + ∑ i ∈ s, (i.val + 1 - (17 - k)) := by
      simp [sum_add_distrib, hs]
    _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ s)) _

private theorem group_sizes {α : Type*} [Fintype α] (e : α ≃ Fin 16)
    (w : α → ℤ) (five : (magnitudes w).card = 5)
    (sizes : ∀ k ∈ magnitudes w, 3 ≤ (group w k).card) :
    ∃ q ∈ magnitudes w, (group w q).card = 4 ∧
      ∀ k ∈ (magnitudes w).erase q, (group w k).card = 3 := by
  have total := card_groups e w
  have exists_large : ∃ q ∈ magnitudes w, 3 < (group w q).card := by
    by_contra! h
    have bound := sum_le_sum (s := magnitudes w) (fun k hk => h k hk)
    simp [total, five] at bound
  obtain ⟨q, hq, hlarge⟩ := exists_large
  have ercard : ((magnitudes w).erase q).card = 4 := by simp [hq, five]
  have lower : 12 ≤ ∑ k ∈ (magnitudes w).erase q, (group w k).card := by
    simpa [ercard] using sum_le_sum (s := (magnitudes w).erase q)
      (fun k hk => sizes k (mem_of_mem_erase hk))
  rw [← sum_erase_add _ _ hq] at total
  have hquad : (group w q).card = 4 := by omega
  refine ⟨q, hq, hquad, ?_⟩
  have eq : (∑ k ∈ (magnitudes w).erase q, 3) =
      ∑ k ∈ (magnitudes w).erase q, (group w k).card := by
    simp [ercard]
    omega
  intro k hk
  exact ((sum_eq_sum_iff_of_le (fun j hj => sizes j (mem_of_mem_erase hj))).mp eq k hk).symm

private theorem triple_sides {α : Type*} [Fintype α] {n : ℕ}
    (e : α ≃ Fin 16) (w : α → ℤ) (bal : Balanced n e w)
    {k : ℕ} (hk : k ∈ magnitudes w) (hpos : 0 < k) (hcard : (group w k).card = 3) :
    ∃ s t : Finset α, s ⊆ group w k ∧ t ⊆ group w k ∧ s.card = 1 ∧ t.card = 2 ∧
      (∑ v ∈ s, label n e v) = (∑ v ∈ t, label n e v) ∧
      ∑ v ∈ group w k, label n e v = 2 * ∑ v ∈ s, label n e v := by
  have ⟨hp, hn⟩ := sign_cards_pos e w bal hk
  have hc := card_group w hpos
  have ⟨ps, ns⟩ := sides_subset w k
  by_cases h : (positive w k).card = 1
  · exact ⟨_, _, ps, ns, h, by omega, bal k hk, sum_label_group e w bal hk hpos⟩
  · refine ⟨_, _, ns, ps, by omega, by omega, (bal k hk).symm, ?_⟩
    rw [sum_label_group e w bal hk hpos, bal k hk]

/-- Sixteen consecutive labels balancing five nonzero magnitudes force base order
five, four classes split one against two, and one class split two against two. -/
theorem eight_order_eq_five {α : Type*} [Fintype α] {n : ℕ}
    (e : α ≃ Fin 16) (w : α → ℤ) (bal : Balanced n e w)
    (five : (magnitudes w).card = 5) (fits : ∀ v, 0 < (w v).natAbs ∧ (w v).natAbs ≤ n) :
    n = 5 ∧ ∃ q ∈ magnitudes w, (positive w q).card = 2 ∧ (negative w q).card = 2 ∧
      ∀ k ∈ (magnitudes w).erase q, (group w k).card = 3 := by
  classical
  have bounds (k : ℕ) (hk : k ∈ magnitudes w) : 0 < k ∧ k ≤ n := by
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    exact fits v
  have subset : magnitudes w ⊆ Icc 1 n := fun k hk => mem_Icc.mpr (bounds k hk)
  have nmin : 5 ≤ n := by simpa [five] using card_le_card subset
  obtain ⟨q, hq, hquad, htriples⟩ := group_sizes e w five
    (fun k hk => group_card_ge_three e w bal hk (bounds k hk).1)
  let triples := (magnitudes w).erase q
  have triples_card : triples.card = 4 := by simp [triples, hq, five]
  have choose_sides (k : ℕ) :
      ∃ s t : Finset α, k ∈ triples → s ⊆ group w k ∧ t ⊆ group w k ∧
        s.card = 1 ∧ t.card = 2 ∧
        (∑ v ∈ s, label n e v) = (∑ v ∈ t, label n e v) ∧
        ∑ v ∈ group w k, label n e v = 2 * ∑ v ∈ s, label n e v := by
    by_cases hk : k ∈ triples
    · obtain ⟨s, t, sides⟩ := triple_sides e w bal (mem_of_mem_erase hk)
        (bounds k (mem_of_mem_erase hk)).1 (htriples k hk)
      exact ⟨s, t, fun _ => sides⟩
    · exact ⟨∅, ∅, fun h => (hk h).elim⟩
  choose s t sides using choose_sides
  have hs k hk := (sides k hk).1
  have ht k hk := (sides k hk).2.1
  have cs k hk := (sides k hk).2.2.1
  have ct k hk := (sides k hk).2.2.2.1
  have sums k hk := (sides k hk).2.2.2.2.1
  have disjoint_s := disjoint_groups w hs
  have disjoint_t := disjoint_groups w ht
  have card_s : (triples.biUnion s).card = 4 := by
    rw [card_biUnion disjoint_s]
    rw [sum_congr rfl cs]
    simp [triples_card]
  have card_t : (triples.biUnion t).card = 8 := by
    rw [card_biUnion disjoint_t]
    rw [sum_congr rfl ct]
    simp [triples_card]
  have eq : ∑ v ∈ triples.biUnion s, label n e v = ∑ v ∈ triples.biUnion t, label n e v := by
    rw [sum_biUnion disjoint_s, sum_biUnion disjoint_t]
    exact sum_congr rfl sums
  have s_upper := offset_sum_upper ((triples.biUnion s).map e.toEmbedding) 4 (by simp [card_s])
  have t_lower := offset_sum_lower ((triples.biUnion t).map e.toEmbedding) (by simp [card_t])
  have excess : (∑ i : Fin 16, (i.val + 1 - (17 - 4))) = 6 := by decide
  rw [excess] at s_upper
  rw [sum_labels_on, sum_labels_on, card_s, card_t] at eq
  have hn : n = 5 := by omega
  subst n
  have no_singleton (hsingle : (positive w q).card = 1 ∨ (negative w q).card = 1) :
      False := by
    have pos_half := sum_label_group e w bal hq (bounds q hq).1
    have neg_half : ∑ v ∈ group w q, label 5 e v =
        2 * ∑ v ∈ negative w q, label 5 e v := by rw [pos_half, bal q hq]
    have ⟨ps, ns⟩ := sides_subset w q
    let chosen (k : ℕ) := if k = q then
      (if (positive w q).card = 1 then positive w q else negative w q) else s k
    have chosen_card (k : ℕ) (hk : k ∈ magnitudes w) : (chosen k).card = 1 := by
      by_cases h : k = q
      · subst k
        simp only [chosen, ite_true]
        split <;> omega
      · simpa [chosen, h] using cs k (mem_erase.mpr ⟨h, hk⟩)
    have chosen_subset (k : ℕ) (hk : k ∈ magnitudes w) : chosen k ⊆ group w k := by
      by_cases h : k = q
      · subst k
        simp only [chosen, ite_true]
        split <;> assumption
      · simpa [chosen, h] using hs k (mem_erase.mpr ⟨h, hk⟩)
    have chosen_half (k : ℕ) (hk : k ∈ magnitudes w) :
        ∑ v ∈ group w k, label 5 e v = 2 * ∑ v ∈ chosen k, label 5 e v := by
      by_cases h : k = q
      · subst k
        simp only [chosen, ite_true]
        split <;> assumption
      · simpa [chosen, h] using (sides k (mem_erase.mpr ⟨h, hk⟩)).2.2.2.2.2
    let singles := (magnitudes w).biUnion chosen
    have singles_card : singles.card = 5 := by
      dsimp [singles]
      rw [card_biUnion (disjoint_groups w chosen_subset)]
      rw [sum_congr rfl chosen_card]
      simp [five]
    have htotal := sum_label 5 e
    have all_offsets : (∑ i : Fin 16, (i.val + 1)) = 136 := by decide
    rw [all_offsets, ← sum_groups w (label 5 e)] at htotal
    have hhalf : ∑ k ∈ magnitudes w, ∑ v ∈ group w k, label 5 e v =
        2 * ∑ v ∈ singles, label 5 e v := by
      rw [show singles = (magnitudes w).biUnion chosen from rfl,
        sum_biUnion (disjoint_groups w chosen_subset), mul_sum]
      exact sum_congr rfl chosen_half
    rw [hhalf, sum_labels_on, singles_card] at htotal
    have hbound := offset_sum_upper (singles.map e.toEmbedding) 5 (by simp [singles_card])
    have excess_five : (∑ i : Fin 16, (i.val + 1 - (17 - 5))) = 10 := by decide
    rw [excess_five] at hbound
    omega
  have ⟨hp, hm⟩ := sign_cards_pos e w bal hq
  have hsplit := card_group w (bounds q hq).1
  have hp' : (positive w q).card ≠ 1 := fun h => no_singleton (Or.inl h)
  have hm' : (negative w q).card ≠ 1 := fun h => no_singleton (Or.inr h)
  exact ⟨rfl, q, hq, by omega, by omega, htriples⟩

private theorem length_mem_iff {L : ℕ} :
    L ∈ DDMOGFiveNodeFamilies.fiveNodeLengths 2 ↔
      3 ≤ L ∧ ∃ (n : ℕ) (e : Fin 2 × Fin L ≃ Fin (2 * L)),
        (∀ v, 0 < (rowWeight e v).natAbs ∧ (rowWeight e v).natAbs ≤ n) ∧
          Balanced n e (rowWeight e) ∧ (magnitudes (rowWeight e)).card = 5 := by
  constructor
  · rintro ⟨hL, V, _, G, g, h, hG, hg, ha⟩
    let : NeZero L := ⟨by omega⟩
    obtain ⟨o, ho⟩ := (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG hg).mpr ⟨h, ha⟩
    obtain ⟨e, rfl⟩ := exists_oneBased ho.1
    exact ⟨hL, _, e, (cycleLabelAt_iff hL _ e).mp ho⟩
  · rintro ⟨hL, n, e, he⟩
    let : NeZero L := ⟨by omega⟩
    let G : Digraph (Fin n) := ⊥
    let g (i : Fin n) : ℤ := i.val + 1
    have hG : Std.Asymm G.Adj := asymm_def.mpr (by simp [G])
    have hl : WeightedSum.CycleLabelAt 5 (Fintype.card (Fin n)) (oneBased e) := by
      rw [Fintype.card_fin]
      exact (cycleLabelAt_iff hL n e).mpr he
    obtain ⟨h, hh⟩ :=
      (WeightedSum.exists_cycleLabelAt_iff_attachment hL hG (edgeless_ddm n)).mp ⟨_, hl⟩
    exact ⟨hL, Fin n, inferInstance, G, g, h, hG, edgeless_ddm n, hh⟩

/-- Ten is attained. Among shorter common lengths, only eight can support
five attachments, and every length-eight realization has a row representation
on the sixteen labels above a base of order five. -/
theorem twoCycles_fiveNode_bounds :
    10 ∈ DDMOGFiveNodeFamilies.fiveNodeLengths 2 ∧
    ∀ L ∈ DDMOGFiveNodeFamilies.fiveNodeLengths 2, L < 10 →
      L = 8 ∧ ∃ e : Fin 2 × Fin 8 ≃ Fin 16,
        (∀ v, 0 < (rowWeight e v).natAbs ∧ (rowWeight e v).natAbs ≤ 5) ∧
        Balanced 5 e (rowWeight e) ∧ (magnitudes (rowWeight e)).card = 5 := by
  constructor
  · let e := table (p := 2) (L := 10)
      #v[0, 9, 1, 5, 2, 8, 7, 6, 3, 4, 10, 19, 13, 15, 17, 12, 16, 14, 11, 18]
      (by decide)
    refine length_mem_iff.mpr ⟨by decide, 5, e, by decide, ?_, by decide⟩
    unfold Balanced
    decide
  · intro L hL hshort
    obtain ⟨_, n, e, fits, bal, five⟩ := length_mem_iff.mp hL
    have sizes (k : ℕ) (hk : k ∈ magnitudes (rowWeight e)) :
        3 ≤ (group (rowWeight e) k).card := by
      obtain ⟨v, _, rfl⟩ := mem_image.mp hk
      exact group_card_ge_three e _ bal (mem_image.mpr ⟨v, mem_univ _, rfl⟩) (fits v).1
    have total : 15 ≤ 2 * L := by
      simpa [five, card_groups e (rowWeight e)] using sum_le_sum sizes
    have not_nine : L ≠ 9 := by
      rintro rfl
      obtain ⟨k, hk⟩ := even_label_sum_of_balanced e (rowWeight e) (fun v => (fits v).1) bal
      omega
    obtain rfl : L = 8 := by omega
    have hn := (eight_order_eq_five e (rowWeight e) bal five fits).1
    subst n
    exact ⟨rfl, e, fits, bal, five⟩

private abbrev SidePartition := List (List ℤ × List ℤ)

private def octagonLabels : List ℤ := (List.range' 6 16).map Int.ofNat

private def withoutLabels (remaining : List ℤ) (used : Finset ℤ) : List ℤ :=
  remaining.filter fun x => x ∉ used

private def enumerateSides : List ℤ → List ℤ → List SidePartition
  | [], [a, b, c, d] => if a + d = b + c then [[([a, d], [b, c])]] else []
  | [], _ => []
  | x :: xs, remaining =>
    remaining.flatMap fun a =>
      remaining.flatMap fun b =>
        if a < b ∧ a + b = x then
          (enumerateSides xs (withoutLabels remaining {a, b})).map (([x], [a, b]) :: ·)
        else []

private def singletonChoices : List (List ℤ) :=
  (octagonLabels.sublistsLen 4).filter fun xs => 76 ≤ xs.sum

private def enumeratePartitions : List SidePartition :=
  singletonChoices.flatMap fun xs => enumerateSides xs (withoutLabels octagonLabels xs.toFinset)

private def sidePartitions : List SidePartition :=
  [[([16],[6,10]),([19],[7,12]),([20],[9,11]),([21],[8,13]),([14,18],[15,17])],
   [([16],[6,10]),([19],[8,11]),([20],[7,13]),([21],[9,12]),([14,18],[15,17])],
   [([16],[7,9]),([19],[6,13]),([20],[8,12]),([21],[10,11]),([14,18],[15,17])],
   [([17],[6,11]),([19],[9,10]),([20],[8,12]),([21],[7,14]),([13,18],[15,16])],
   [([17],[7,10]),([19],[8,11]),([20],[6,14]),([21],[9,12]),([13,18],[15,16])],
   [([17],[8,9]),([19],[7,12]),([20],[6,14]),([21],[10,11]),([13,18],[15,16])],
   [([18],[7,11]),([19],[9,10]),([20],[8,12]),([21],[6,15]),([13,17],[14,16])],
   [([18],[8,10]),([19],[7,12]),([20],[9,11]),([21],[6,15]),([13,17],[14,16])]]

private theorem withoutLabels_toFinset (xs : List ℤ) (s : Finset ℤ) :
    (withoutLabels xs s).toFinset = xs.toFinset \ s := by
  ext x
  simp [withoutLabels]

private theorem enumerateSides_complete (partners : ℤ → ℤ × ℤ)
    {xs remaining : List ℤ} {a b c d : ℤ} (distinct : xs.Nodup)
    (ordered : remaining.Pairwise (· < ·))
    (quad_order : [a, b, c, d].Pairwise (· < ·)) (quad_sum : a + d = b + c)
    (pairs : ∀ x ∈ xs, (partners x).1 < (partners x).2 ∧ (partners x).1 + (partners x).2 = x)
    (disjoint_pairs : (xs.toFinset : Set ℤ).PairwiseDisjoint
      (fun x => ({(partners x).1, (partners x).2} : Finset ℤ)))
    (disjoint_quad : ∀ x ∈ xs, Disjoint ({(partners x).1, (partners x).2} : Finset ℤ) {a, b, c, d})
    (cover : remaining.toFinset =
      (xs.toFinset.biUnion fun x => {(partners x).1, (partners x).2}) ∪ {a, b, c, d}) :
    (xs.map (fun x => ([x], [(partners x).1, (partners x).2])) ++ [([a, d], [b, c])]) ∈
      enumerateSides xs remaining := by
  induction xs generalizing remaining with
  | nil =>
    have heq : remaining = [a, b, c, d] := ordered.eq_of_mem_iff quad_order fun x => by
      simpa using congrArg (fun s : Finset ℤ => x ∈ s) cover
    subst remaining
    simp [enumerateSides, quad_sum]
  | cons x xs ih =>
    let P (z : ℤ) : Finset ℤ := {(partners z).1, (partners z).2}
    have hd := List.nodup_cons.mp distinct
    have hp : ∀ z ∈ xs, z ∈ x :: xs := fun z hz => List.mem_cons_of_mem x hz
    have heq : remaining.toFinset = P x ∪ (xs.toFinset.biUnion P ∪ {a, b, c, d}) := by
      simpa only [P, List.toFinset_cons, biUnion_insert, union_assoc] using cover
    have hdisj : Disjoint (P x) (xs.toFinset.biUnion P ∪ {a, b, c, d}) := by
      refine disjoint_union_right.mpr ⟨(disjoint_biUnion_right _ _ _).mpr ?_, disjoint_quad x (by simp)⟩
      intro y hy
      exact disjoint_pairs (by simp) (by simpa using hp y (List.mem_toFinset.mp hy))
        (fun h => hd.1 (h ▸ List.mem_toFinset.mp hy))
    have hleft : (partners x).1 ∈ remaining := List.mem_toFinset.mp (by rw [heq]; simp [P])
    have hright : (partners x).2 ∈ remaining := List.mem_toFinset.mp (by rw [heq]; simp [P])
    have hfiltered : (withoutLabels remaining (P x)).toFinset =
        xs.toFinset.biUnion P ∪ {a, b, c, d} := by
      rw [withoutLabels_toFinset, heq, union_sdiff_cancel_left hdisj]
    rw [enumerateSides, List.mem_flatMap]
    refine ⟨_, hleft, List.mem_flatMap.mpr ⟨_, hright, ?_⟩⟩
    rw [ite_eq_left (pairs x (by simp))]
    exact List.mem_map.mpr ⟨_, ih hd.2 (ordered.sublist List.filter_sublist)
      (fun y hy => pairs y (hp y hy))
      (fun y hy z hz hne => disjoint_pairs
        (by simpa using hp y (List.mem_toFinset.mp hy))
        (by simpa using hp z (List.mem_toFinset.mp hz)) hne)
      (fun y hy => disjoint_quad y (hp y hy)) hfiltered, rfl⟩

private theorem octagonLabels_ordered : octagonLabels.Pairwise (· < ·) := by decide

private theorem enumeratePartitions_complete (partners : ℤ → ℤ × ℤ)
    {singles : List ℤ} {a b c d : ℤ}
    (ordered : singles.Pairwise (· < ·)) (labels : singles ⊆ octagonLabels)
    (four : singles.length = 4) (threshold : 76 ≤ singles.sum)
    (quad_order : [a, b, c, d].Pairwise (· < ·)) (quad_sum : a + d = b + c)
    (pairs : ∀ x ∈ singles, (partners x).1 < (partners x).2 ∧ (partners x).1 + (partners x).2 = x)
    (disjoint_pairs : (singles.toFinset : Set ℤ).PairwiseDisjoint
      (fun x => ({(partners x).1, (partners x).2} : Finset ℤ)))
    (disjoint_quad : ∀ x ∈ singles, Disjoint ({(partners x).1, (partners x).2} : Finset ℤ) {a, b, c, d})
    (cover : octagonLabels.toFinset \ singles.toFinset =
      (singles.toFinset.biUnion fun x => {(partners x).1, (partners x).2}) ∪ {a, b, c, d}) :
    (singles.map (fun x => ([x], [(partners x).1, (partners x).2])) ++ [([a, d], [b, c])]) ∈
      enumeratePartitions := by
  have sub := List.sublist_of_subperm_of_pairwise
    (List.subperm_of_subset ordered.nodup labels) ordered octagonLabels_ordered
  refine List.mem_flatMap.mpr ⟨singles, ?_, ?_⟩
  · exact List.mem_filter.mpr ⟨List.mem_sublistsLen.mpr ⟨sub, four⟩, decide_eq_true threshold⟩
  · exact enumerateSides_complete partners ordered.nodup
      (octagonLabels_ordered.sublist List.filter_sublist) quad_order quad_sum
      pairs disjoint_pairs disjoint_quad (by rwa [withoutLabels_toFinset])

private theorem enumeratePartitions_eq :
    enumeratePartitions.toFinset = sidePartitions.toFinset := by
  decide +kernel

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeTwoCycles
