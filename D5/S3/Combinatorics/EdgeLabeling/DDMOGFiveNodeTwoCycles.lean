/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeTwoCycles
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeTwoCycles
   mirror-E: none(waiver:kernel-replayed-certificate)
   anchors: []
   utility: kind=checker; basis=refutes=gid:D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeTwoCycles.claim; result=D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeTwoCycles.eight_not_mem; claim=D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeTwoCycles.claim
   digest: The minimum common length of two directed cycles with five attachments. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeFamilies

/-! The two-cycle, five-attachment case of Question 1.10 of arXiv:2611.10196v1. -/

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
      (∑ v ∈ group w k, label n e v = 2 * ∑ v ∈ s, label n e v) ∧
      ((s = positive w k ∧ t = negative w k) ∨ (s = negative w k ∧ t = positive w k)) := by
  have ⟨hp, hn⟩ := sign_cards_pos e w bal hk
  have hc := card_group w hpos
  have ⟨ps, ns⟩ := sides_subset w k
  by_cases h : (positive w k).card = 1
  · exact ⟨_, _, ps, ns, h, by omega, bal k hk, sum_label_group e w bal hk hpos,
      Or.inl ⟨rfl, rfl⟩⟩
  · refine ⟨_, _, ns, ps, by omega, by omega, (bal k hk).symm, ?_, Or.inr ⟨rfl, rfl⟩⟩
    rw [sum_label_group e w bal hk hpos, bal k hk]

/-- Sixteen consecutive labels balancing five nonzero magnitudes force base order
five, four classes split one against two, and one class split two against two. -/
private theorem eight_order_eq_five {α : Type*} [Fintype α] {n : ℕ}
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
        (∑ v ∈ group w k, label n e v = 2 * ∑ v ∈ s, label n e v) ∧
        ((s = positive w k ∧ t = negative w k) ∨ (s = negative w k ∧ t = positive w k)) := by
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
      · simpa [chosen, h] using (sides k (mem_erase.mpr ⟨h, hk⟩)).2.2.2.2.2.1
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
private theorem twoCycles_fiveNode_bounds :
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
    (disjoint_quad : ∀ x ∈ xs,
      Disjoint ({(partners x).1, (partners x).2} : Finset ℤ) {a, b, c, d})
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
      refine disjoint_union_right.mpr
        ⟨(disjoint_biUnion_right _ _ _).mpr ?_, disjoint_quad x (by simp)⟩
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
    (disjoint_quad : ∀ x ∈ singles,
      Disjoint ({(partners x).1, (partners x).2} : Finset ℤ) {a, b, c, d})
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

private def octagonLabel {α : Type*} (e : α ≃ Fin 16) : α ↪ ℤ :=
  ⟨fun v => label 5 e v, by
    intro u v h
    apply e.injective
    apply Fin.ext
    change (label 5 e u : ℤ) = (label 5 e v : ℤ) at h
    simp only [label] at h
    omega⟩

private theorem all_octagonLabels {α : Type*} [Fintype α] (e : α ≃ Fin 16) :
    univ.map (octagonLabel e) = octagonLabels.toFinset := by
  ext x
  simp only [mem_map, mem_univ, true_and, List.mem_toFinset, octagonLabels, List.mem_map]
  constructor
  · rintro ⟨v, rfl⟩
    refine ⟨label 5 e v, List.mem_range'.mpr ?_, rfl⟩
    exact ⟨(e v).val, (e v).isLt, by unfold label; omega⟩
  · rintro ⟨n, hn, rfl⟩
    have bounds := List.mem_range'.mp hn
    simp at bounds
    refine ⟨e.symm ⟨n - 6, by omega⟩, ?_⟩
    simp [octagonLabel, label]
    omega

private theorem pair_of_card_two {s : Finset ℤ} (hs : s.card = 2) :
    ∃ a b : ℤ, a < b ∧ s = {a, b} := by
  obtain ⟨a, b, hne, rfl⟩ := card_eq_two.mp hs
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨a, b, h, rfl⟩
  · exact ⟨b, a, h, by rw [pair_comm]⟩

private theorem ordered_quad {U V : Finset ℤ} (hu : U.card = 2) (hv : V.card = 2)
    (disj : Disjoint U V) (sums : ∑ x ∈ U, x = ∑ x ∈ V, x) :
    ∃ a b c d : ℤ, [a, b, c, d].Pairwise (· < ·) ∧ a + d = b + c ∧
      ((U = {a, d} ∧ V = {b, c}) ∨ (V = {a, d} ∧ U = {b, c})) := by
  obtain ⟨p, q, hpq, rfl⟩ := pair_of_card_two hu
  obtain ⟨r, s, hrs, rfl⟩ := pair_of_card_two hv
  have hne : p ≠ r := by
    intro h
    have hp : p ∈ ({p, q} : Finset ℤ) := by simp
    have hr : p ∈ ({r, s} : Finset ℤ) := by simp [h]
    exact disjoint_left.mp disj hp hr
  have hsum : p + q = r + s := by
    simpa [sum_insert, hpq.ne, hrs.ne] using sums
  have ordered (a b c d : ℤ) (hab : a < b) (hbc : b < c) (hcd : c < d) :
      [a, b, c, d].Pairwise (· < ·) := by
    simp [List.pairwise_cons, hab, hbc, hcd,
      hab.trans hbc, hbc.trans hcd, hab.trans (hbc.trans hcd)]
  rcases lt_or_gt_of_ne hne with h | h
  · exact ⟨p, r, s, q, ordered p r s q h hrs (by omega), hsum, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨r, p, q, s, ordered r p q s h hpq (by omega), hsum.symm, Or.inr ⟨rfl, rfl⟩⟩

private def RepresentsSides {α : Type*} [Fintype α] (e : α ≃ Fin 16) (w : α → ℤ)
    (side : List ℤ × List ℤ) (k : ℕ) : Prop :=
  let pos := (positive w k).map (octagonLabel e)
  let neg := (negative w k).map (octagonLabel e)
  (side.1.toFinset = pos ∧ side.2.toFinset = neg) ∨
    (side.1.toFinset = neg ∧ side.2.toFinset = pos)

private theorem balanced_side_partition {α : Type*} [Fintype α] (e : α ≃ Fin 16)
    (w : α → ℤ) (bal : Balanced 5 e w) (five : (magnitudes w).card = 5)
    (fits : ∀ v, 0 < (w v).natAbs ∧ (w v).natAbs ≤ 5) :
    ∃ p ∈ sidePartitions, ∀ side ∈ p, ∃ k ∈ magnitudes w, RepresentsSides e w side k := by
  classical
  obtain ⟨_, q, hq, hpos, hneg, htriples⟩ := eight_order_eq_five e w bal five fits
  let triples := (magnitudes w).erase q
  have triples_card : triples.card = 4 := by simp [triples, hq, five]
  have positive_mag : ∀ k ∈ magnitudes w, 0 < k := by
    rintro _ hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    exact (fits v).1
  let : Nonempty α := ⟨e.symm 0⟩
  let L := octagonLabel e
  have sum_map_labels (s : Finset α) : ∑ x ∈ s.map L, x = ∑ v ∈ s, (label 5 e v : ℤ) :=
    sum_map s L id
  have mapped_sum_eq (s t : Finset α) (h : ∑ v ∈ s, label 5 e v = ∑ v ∈ t, label 5 e v) :
      ∑ x ∈ s.map L, x = ∑ x ∈ t.map L, x := by
    rw [sum_map_labels, sum_map_labels]
    exact_mod_cast h
  have triple_data (k : ℕ) : ∃ (s t : Finset α) (x : ℤ) (pair : ℤ × ℤ),
      k ∈ triples → s ⊆ group w k ∧ t ⊆ group w k ∧
        s.map L = {x} ∧ t.map L = {pair.1, pair.2} ∧ pair.1 < pair.2 ∧ pair.1 + pair.2 = x ∧
        (∑ v ∈ s, label 5 e v) = (∑ v ∈ t, label 5 e v) ∧
        ((s = positive w k ∧ t = negative w k) ∨ (s = negative w k ∧ t = positive w k)) := by
    by_cases hk : k ∈ triples
    · have hm := mem_of_mem_erase hk
      obtain ⟨s, t, hs, ht, h1, h2, sums, _, signs⟩ :=
        triple_sides e w bal hm (positive_mag k hm) (htriples k hk)
      obtain ⟨x, hx⟩ := card_eq_one.mp (by simpa using h1 : (s.map L).card = 1)
      obtain ⟨a, b, hab, ht'⟩ := pair_of_card_two (by simpa using h2 : (t.map L).card = 2)
      have eq := mapped_sum_eq s t sums
      rw [hx, ht', sum_singleton, sum_insert (by simpa using hab.ne), sum_singleton] at eq
      exact ⟨s, t, x, (a, b), fun _ => ⟨hs, ht, hx, ht', hab, eq.symm, sums, signs⟩⟩
    · exact ⟨∅, ∅, 0, (0, 0), fun h => (hk h).elim⟩
  choose s t single pair data using triple_data
  have s_sub k hk := (data k hk).1
  have t_sub k hk := (data k hk).2.1
  have s_eq k hk := (data k hk).2.2.1
  have t_eq k hk := (data k hk).2.2.2.1
  have pair_order k hk := (data k hk).2.2.2.2.1
  have pair_sum k hk := (data k hk).2.2.2.2.2.1
  have sums k hk := (data k hk).2.2.2.2.2.2.1
  have signs k hk := (data k hk).2.2.2.2.2.2.2
  have key (k : ℕ) (hk : k ∈ triples) :
      (w (Function.invFun L (single k))).natAbs = k := by
    have hx : single k ∈ (s k).map L := by rw [s_eq k hk]; simp
    obtain ⟨v, hv, hvx⟩ := mem_map.mp hx
    rw [← hvx, Function.leftInverse_invFun L.injective v]
    exact (mem_filter.mp (s_sub k hk hv)).2
  have single_inj : Set.InjOn single (triples : Set ℕ) := by
    intro i hi j hj hij
    rw [← key i hi, ← key j hj, hij]
  let S := triples.image single
  let partners (x : ℤ) := pair ((w (Function.invFun L x)).natAbs)
  have partner_eq (k : ℕ) (hk : k ∈ triples) : partners (single k) = pair k := by
    simp only [partners, key k hk]
  let T (x : ℤ) : Finset ℤ := {(partners x).1, (partners x).2}
  have mapped_t (k : ℕ) (hk : k ∈ triples) : T (single k) = (t k).map L := by
    simp only [T, partner_eq k hk, t_eq k hk]
  let U := (positive w q).map L
  let V := (negative w q).map L
  have uv : Disjoint U V := (disjoint_map L).mpr (disjoint_signs w (positive_mag q hq))
  obtain ⟨a, b, c, d, quad_order, quad_sum, quad_signs⟩ := ordered_quad
    (by simpa [U] using hpos) (by simpa [V] using hneg) uv (mapped_sum_eq _ _ (bal q hq))
  have quad_union : U ∪ V = {a, b, c, d} := by
    rcases quad_signs with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · rw [hu, hv]
      ext x
      simp
      tauto
    · rw [hu, hv]
      ext x
      simp
  have quad_map : (group w q).map L = ({a, b, c, d} : Finset ℤ) := by
    rw [← split_group w q, map_union]
    exact quad_union
  have across {i j : ℕ} (hi : i ∈ magnitudes w) (hj : j ∈ magnitudes w) (hne : i ≠ j) :
      Disjoint ((group w i).map L) ((group w j).map L) :=
    (disjoint_map L).mpr (disjoint_groups w (fun _ _ => Subset.rfl) hi hj hne)
  have pair_in_group (k : ℕ) (hk : k ∈ triples) : T (single k) ⊆ (group w k).map L := by
    rw [mapped_t k hk]
    exact map_subset_map.mpr (t_sub k hk)
  have singles_in_labels : S ⊆ octagonLabels.toFinset := by
    rintro _ hx
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    rw [← all_octagonLabels e, ← show L = octagonLabel e from rfl]
    apply map_subset_map.mpr (subset_univ (s k))
    rw [s_eq k hk]
    simp
  have pairs_disj : (S : Set ℤ).PairwiseDisjoint T := by
    intro x hx y hy hne
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
    exact (across (mem_of_mem_erase hi) (mem_of_mem_erase hj) (ne_of_apply_ne single hne)).mono
      (pair_in_group i hi) (pair_in_group j hj)
  have pair_quad_disj (x : ℤ) (hx : x ∈ S) : Disjoint (T x) {a, b, c, d} := by
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    rw [← quad_map]
    exact (across (mem_of_mem_erase hk) hq (mem_erase.mp hk).1).mono_left (pair_in_group k hk)
  have hs_card : S.card = 4 := (card_image_of_injOn single_inj).trans triples_card
  have card_t (k : ℕ) (hk : k ∈ triples) : (t k).card = 2 := by
    rw [← card_map (f := L), t_eq k hk]
    simp [(pair_order k hk).ne]
  have cover : octagonLabels.toFinset \ S = S.biUnion T ∪ {a, b, c, d} := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hl, hns⟩ := mem_sdiff.mp hx
      rw [← all_octagonLabels e] at hl
      obtain ⟨v, _, rfl⟩ := mem_map.mp hl
      let k := (w v).natAbs
      have hk : k ∈ magnitudes w := mem_image.mpr ⟨v, mem_univ _, rfl⟩
      have hg : v ∈ group w k := by simp [group, k]
      by_cases heq : k = q
      · exact mem_union_right _ (quad_map ▸ mem_map.mpr ⟨v, heq ▸ hg, rfl⟩)
      · have ht : k ∈ triples := mem_erase.mpr ⟨heq, hk⟩
        have split : s k ∪ t k = group w k := by
          rcases signs k ht with ⟨hs, ht'⟩ | ⟨hs, ht'⟩
          · rw [hs, ht', split_group]
          · rw [hs, ht', union_comm, split_group]
        have single_mem : single k ∈ S := mem_image_of_mem single ht
        rw [← split, mem_union] at hg
        rcases hg with hv | hv
        · have h := (mem_map (f := L)).mpr ⟨v, hv, rfl⟩
          rw [s_eq k ht, mem_singleton] at h
          exact (hns (h.symm ▸ single_mem)).elim
        · apply mem_union_left
          exact mem_biUnion.mpr ⟨single k, single_mem, mapped_t k ht ▸ mem_map.mpr ⟨v, hv, rfl⟩⟩
    · have ht_card : ∀ x ∈ S, (T x).card = 2 := by
        intro x hx
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
        rw [mapped_t k hk, card_map, card_t k hk]
      have hquad_card : ({a, b, c, d} : Finset ℤ).card = 4 := by
        rw [← quad_union, card_union_of_disjoint uv]
        simp [U, V, hpos, hneg]
      have hall : octagonLabels.toFinset.card = 16 := by decide
      rw [card_sdiff_of_subset singles_in_labels, hall, hs_card,
        card_union_of_disjoint ((disjoint_biUnion_left _ _ _).mpr pair_quad_disj),
        card_biUnion pairs_disj, sum_congr rfl ht_card, hquad_card]
      simp [hs_card]
  let singles := octagonLabels.filter fun x => x ∈ S
  have singles_order : singles.Pairwise (· < ·) :=
    octagonLabels_ordered.sublist List.filter_sublist
  have singles_set : singles.toFinset = S := by
    ext x
    simp [singles, and_iff_right_of_imp (fun hx => List.mem_toFinset.mp (singles_in_labels hx))]
  have singles_mem {x : ℤ} (hx : x ∈ singles) : x ∈ S :=
    singles_set ▸ List.mem_toFinset.mpr hx
  have threshold : (76 : ℤ) ≤ singles.sum := by
    have disj := disjoint_groups w t_sub
    have card_all : (triples.biUnion t).card = 8 := by
      rw [card_biUnion disj, sum_congr rfl card_t]
      simp [triples_card]
    have low := offset_sum_lower ((triples.biUnion t).map e.toEmbedding) (by simp [card_all])
    have lower : 76 ≤ ∑ v ∈ triples.biUnion t, label 5 e v := by
      rw [sum_labels_on, card_all]
      omega
    have equal : ∑ x ∈ S, x = ∑ v ∈ triples.biUnion t, (label 5 e v : ℤ) := by
      rw [sum_image single_inj, sum_biUnion disj]
      refine sum_congr rfl fun k hk => ?_
      have h := mapped_sum_eq (s k) (t k) (sums k hk)
      rw [s_eq k hk, sum_singleton, sum_map_labels] at h
      exact h
    have singles_sum : singles.sum = ∑ x ∈ S, x := by
      rw [← Multiset.sum_coe, ← singles_set, sum_eq_multiset_sum,
        ← List.toFinset_eq singles_order.nodup]
      simp
    rw [singles_sum, equal]
    exact_mod_cast lower
  let p : SidePartition :=
    (singles.map fun x => ([x], [(partners x).1, (partners x).2])) ++ [([a, d], [b, c])]
  have hp : p ∈ enumeratePartitions := by
    refine enumeratePartitions_complete partners singles_order
      (fun x hx => List.mem_toFinset.mp (singles_in_labels (singles_mem hx)))
      (by rw [← List.toFinset_card_of_nodup singles_order.nodup, singles_set, hs_card])
      threshold quad_order quad_sum
      (fun x hx => ?_) (by rwa [singles_set]) (fun x hx => pair_quad_disj x (singles_mem hx))
      (by rwa [singles_set])
    obtain ⟨k, hk, rfl⟩ := mem_image.mp (singles_mem hx)
    simpa only [partner_eq k hk] using And.intro (pair_order k hk) (pair_sum k hk)
  refine ⟨p, List.mem_toFinset.mp (enumeratePartitions_eq ▸ List.mem_toFinset.mpr hp), ?_⟩
  intro side hside
  rcases List.mem_append.mp hside with h | h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨k, hk, rfl⟩ := mem_image.mp (singles_mem hx)
    refine ⟨k, mem_of_mem_erase hk, ?_⟩
    rcases signs k hk with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · exact Or.inl ⟨by simpa [hs] using (s_eq k hk).symm, by simpa [T, ht] using mapped_t k hk⟩
    · exact Or.inr ⟨by simpa [hs] using (s_eq k hk).symm, by simpa [T, ht] using mapped_t k hk⟩
  · obtain rfl := List.mem_singleton.mp h
    refine ⟨q, hq, ?_⟩
    rcases quad_signs with ⟨hu, hv⟩ | ⟨hv, hu⟩
    · exact Or.inl ⟨by simpa using hu.symm, by simpa using hv.symm⟩
    · exact Or.inr ⟨by simpa using hv.symm, by simpa using hu.symm⟩

private def partitionWeight : SidePartition → List ℤ → ℤ → ℤ
  | (left, right) :: rest, k :: ks, x =>
    if left.contains x then k else if right.contains x then -k else partitionWeight rest ks x
  | _, _, _ => 0
private def partitionLabels (p : SidePartition) : List ℤ :=
  p.flatMap fun (left, right) => left ++ right
private def sideSizes (p : SidePartition) : List (ℕ × ℕ) :=
  p.map fun (left, right) => (left.length, right.length)

private theorem partition_shapes :
    ∀ p ∈ sidePartitions.toFinset,
      (partitionLabels p).Perm octagonLabels ∧
        sideSizes p = [(1, 2), (1, 2), (1, 2), (1, 2), (2, 2)] := by decide +kernel

private def SignedSides (f : ℤ → ℤ) (side : List ℤ × List ℤ) (k : ℤ) : Prop :=
  (∀ x ∈ side.1, f x = k) ∧ (∀ x ∈ side.2, f x = -k)

private theorem choose_signedSides {f : ℤ → ℤ} {p : SidePartition}
    (h : ∀ side ∈ p, ∃ k, SignedSides f side k) :
    ∃ ks, List.Forall₂ (SignedSides f) p ks := by
  induction p with
  | nil => exact ⟨[], .nil⟩
  | cons side rest ih =>
    obtain ⟨k, hk⟩ := h side (by simp)
    obtain ⟨ks, hks⟩ := ih (fun t ht => h t (List.mem_cons_of_mem side ht))
    exact ⟨k :: ks, .cons hk hks⟩

private theorem partitionWeight_eq {f : ℤ → ℤ} {p : SidePartition} {ks : List ℤ}
    (h : List.Forall₂ (SignedSides f) p ks) {x : ℤ} (hx : x ∈ partitionLabels p) :
    partitionWeight p ks x = f x ∧ (f x).natAbs ∈ ks.map Int.natAbs := by
  induction h with
  | nil => simp [partitionLabels] at hx
  | @cons side k rest ks h _ ih =>
    obtain ⟨left, right⟩ := side
    by_cases hl : x ∈ left
    · simp [partitionWeight, hl, h.1 x hl]
    by_cases hr : x ∈ right
    · simp [partitionWeight, hl, hr, h.2 x hr]
    have ht : x ∈ partitionLabels rest := by simpa [partitionLabels, hl, hr] using hx
    obtain ⟨heq, hm⟩ := ih ht
    simp [partitionWeight, hl, hr, heq, hm]

private theorem sum_partitionLabels {f : ℤ → ℤ} {p : SidePartition} {ks : List ℤ}
    (h : List.Forall₂ (SignedSides f) p ks) :
    ((partitionLabels p).map f).sum =
      (List.zipWith (fun (sizes : ℕ × ℕ) k => ((sizes.1 : ℤ) - sizes.2) * k)
        (sideSizes p) ks).sum := by
  have sum_const (l : List ℤ) (k : ℤ) (h : ∀ x ∈ l, f x = k) :
      (l.map f).sum = (l.length : ℤ) * k := by
    rw [List.map_congr_left h]
    change (l.map (Function.const ℤ k)).sum = _
    rw [List.map_const, List.sum_replicate, nsmul_eq_mul]
  induction h with
  | nil => rfl
  | @cons side k rest ks h _ ih =>
    obtain ⟨left, right⟩ := side
    simp only [partitionLabels, List.flatMap_cons, List.map_append, List.sum_append]
    change (left.map f).sum + (right.map f).sum + ((partitionLabels rest).map f).sum = _
    rw [sum_const left k h.1, sum_const right (-k) h.2, ih]
    simp [sideSizes, mul_neg, sub_eq_add_neg, add_mul]

private theorem partitionWeight_of_row (e : Fin 2 × Fin 8 ≃ Fin 16)
    (bal : Balanced 5 e (rowWeight e)) (five : (magnitudes (rowWeight e)).card = 5)
    (fits : ∀ v, 0 < (rowWeight e v).natAbs ∧ (rowWeight e v).natAbs ≤ 5) :
    ∃ p ∈ sidePartitions, ∃ ks : List ℤ,
      (ks.map Int.natAbs).Perm [1, 2, 3, 4, 5] ∧ (ks.take 4).sum = 0 ∧
        ∀ v, partitionWeight p ks (octagonLabel e v) = rowWeight e v := by
  classical
  let L := octagonLabel e
  let f (x : ℤ) := rowWeight e (Function.invFun L x)
  have f_label (v : Fin 2 × Fin 8) : f (L v) = rowWeight e v := by
    simp only [f, Function.leftInverse_invFun L.injective v]
  obtain ⟨p, hp, sides⟩ := balanced_side_partition e (rowWeight e) bal five fits
  have matching (s : List ℤ) (z : ℤ)
      (hs : s.toFinset = (univ.filter fun v => rowWeight e v = z).map L) :
      ∀ x ∈ s, f x = z := by
    intro x hx
    have hm := List.mem_toFinset.mpr hx
    rw [hs] at hm
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hm
    exact (f_label v).trans (mem_filter.mp hv).2
  obtain ⟨ks, rel⟩ := choose_signedSides (f := f) (p := p) (by
    intro side hside
    obtain ⟨k, _, h⟩ := sides side hside
    rcases h with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact ⟨k, matching _ _ hl, matching _ _ hr⟩
    · exact ⟨-(k : ℤ), matching _ _ hl, by simpa using matching _ _ hr⟩)
  obtain ⟨support, sizes⟩ := partition_shapes p (List.mem_toFinset.mpr hp)
  have ks_len : ks.length = 5 := by
    have hs := congrArg List.length sizes
    simpa [sideSizes, ← rel.length_eq] using hs
  have label_mem (v : Fin 2 × Fin 8) : L v ∈ partitionLabels p := support.mem_iff.mpr (by
    apply List.mem_toFinset.mp
    rw [← all_octagonLabels e]
    exact mem_map.mpr ⟨v, mem_univ _, rfl⟩)
  have abs_subset : magnitudes (rowWeight e) ⊆ (ks.map Int.natAbs).toFinset := by
    intro k hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    exact List.mem_toFinset.mpr (f_label v ▸ (partitionWeight_eq rel (label_mem v)).2)
  have abs_set : magnitudes (rowWeight e) = (ks.map Int.natAbs).toFinset := by
    apply eq_of_subset_of_card_le abs_subset
    simpa [ks_len, five] using List.toFinset_card_le (l := ks.map Int.natAbs)
  have mag_eq : magnitudes (rowWeight e) = ([1, 2, 3, 4, 5] : List ℕ).toFinset := by
    apply eq_of_subset_of_card_le
    · intro k hk
      obtain ⟨v, _, rfl⟩ := mem_image.mp hk
      have := fits v
      simp
      omega
    · rw [five]
      decide
  have abs_nodup : (ks.map Int.natAbs).Nodup := by
    change (↑(ks.map Int.natAbs) : Multiset ℕ).Nodup
    apply Multiset.toFinset_card_eq_card_iff_nodup.mp
    simpa [← abs_set, ks_len] using five
  have sum_eq : ((partitionLabels p).map f).sum = 0 := by
    rw [(support.map f).sum_eq]
    have sum_list : (octagonLabels.map f).sum = ∑ x ∈ octagonLabels.toFinset, f x := by
      rw [← List.toFinset_eq octagonLabels_ordered.nodup, sum_eq_multiset_sum]
      change (octagonLabels.map f).sum = ((↑octagonLabels : Multiset ℤ).map f).sum
      rw [Multiset.map_coe, Multiset.sum_coe]
    rw [sum_list, ← all_octagonLabels e, sum_map]
    simp only [f_label, L]
    exact rowWeight_sum e
  refine ⟨p, hp, ks, List.perm_of_nodup_nodup_toFinset_eq abs_nodup (by decide)
    (abs_set.symm.trans mag_eq), ?_, fun v => (partitionWeight_eq rel (label_mem v)).1.trans
      (f_label v)⟩
  rw [sum_partitionLabels rel, sizes] at sum_eq
  simp only [List.length_eq_succ_iff, List.length_eq_zero_iff] at ks_len
  obtain ⟨a, _, rfl, b, _, rfl, c, _, rfl, d, _, rfl, k, _, rfl, rfl⟩ := ks_len
  simp at sum_eq ⊢
  omega
private def baseMagnitudes : List ℕ := [1, 2, 3, 4, 5]

private def signedChoices : ℕ → List ℕ → List (List ℤ)
  | 0, _ => [[]]
  | fuel + 1, remaining =>
    remaining.flatMap fun (k : ℕ) =>
      [(k : ℤ), -(k : ℤ)].flatMap fun z =>
        (signedChoices fuel (remaining.erase k)).map (z :: ·)
private def legalSignatures : List (List ℤ) :=
  (signedChoices 5 baseMagnitudes).filter fun ks => (ks.take 4).sum = 0

private theorem signedChoices_complete (ks : List ℤ) (remaining : List ℕ)
    (distinct : (ks.map Int.natAbs).Nodup)
    (available : ks.map Int.natAbs ⊆ remaining) :
    ks ∈ signedChoices ks.length remaining := by
  induction ks generalizing remaining with
  | nil => simp [signedChoices]
  | cons z zs ih =>
    have hd := List.nodup_cons.mp distinct
    have hz : z.natAbs ∈ remaining := available (by simp)
    have signs : z = (z.natAbs : ℤ) ∨ z = -(z.natAbs : ℤ) := Int.natAbs_eq_iff.mp rfl
    have support : zs.map Int.natAbs ⊆ remaining.erase z.natAbs := by
      intro m hm
      have hne : m ≠ z.natAbs := fun h => hd.1 (h ▸ hm)
      exact List.mem_erase_of_ne hne |>.mpr (available (List.mem_cons_of_mem _ hm))
    change z :: zs ∈ signedChoices (zs.length + 1) remaining
    rw [signedChoices, List.mem_flatMap]
    exact ⟨z.natAbs, hz, List.mem_flatMap.mpr ⟨z, by simpa using signs,
      List.mem_map.mpr ⟨zs, ih _ hd.2 support, rfl⟩⟩⟩

private theorem legalSignatures_complete {ks : List ℤ}
    (perm : (ks.map Int.natAbs).Perm baseMagnitudes) (zero : (ks.take 4).sum = 0) :
    ks ∈ legalSignatures := by
  have length : ks.length = 5 := by simpa [baseMagnitudes] using perm.length_eq
  have distinct : (ks.map Int.natAbs).Nodup := perm.nodup_iff.mpr (by decide)
  unfold legalSignatures
  exact List.mem_filter.mpr ⟨length ▸ signedChoices_complete ks baseMagnitudes distinct perm.subset,
    decide_eq_true zero⟩

private theorem listed_weight_of_row (e : Fin 2 × Fin 8 ≃ Fin 16)
    (bal : Balanced 5 e (rowWeight e)) (five : (magnitudes (rowWeight e)).card = 5)
    (fits : ∀ v, 0 < (rowWeight e v).natAbs ∧ (rowWeight e v).natAbs ≤ 5) :
    ∃ p ∈ sidePartitions, ∃ ks ∈ legalSignatures,
      ∀ v, partitionWeight p ks (octagonLabel e v) = rowWeight e v := by
  obtain ⟨p, hp, ks, perm, sum, agrees⟩ := partitionWeight_of_row e bal five fits
  exact ⟨p, hp, ks, legalSignatures_complete perm sum, agrees⟩

private def followRow (w : ℤ → ℤ) : ℕ → ℤ → ℤ → Option (List ℤ)
  | 0, a, b => some [a, b]
  | n + 1, a, b =>
    let c := a - w b
    if 6 ≤ c ∧ c ≤ 21 then (followRow w n b c).map (a :: ·) else none

private def closesRow (w : ℤ → ℤ) : List ℤ → Bool
  | [a, b, _, _, _, _, g, h] => g - w h == a && h - w a == b
  | _ => false

private def octagonRows (w : ℤ → ℤ) (allowed : List ℤ) (first : ℤ) : List (List ℤ) :=
  (allowed.erase first).filterMap fun second =>
    (followRow w 6 first second).filter fun row =>
      closesRow w row && row.all allowed.contains && decide row.Nodup
private def secondOctagon (w : ℤ → ℤ) (remaining : List ℤ) : Bool :=
  match remaining with
  | [] => false
  | first :: _ => !(octagonRows w remaining first).isEmpty
private def twoRows (w : ℤ → ℤ) : Bool :=
  (octagonRows w octagonLabels 6).any fun row =>
    secondOctagon w (withoutLabels octagonLabels row.toFinset)

private theorem twoRows_of_mem {w : ℤ → ℤ} {row : List ℤ}
    (first : row ∈ octagonRows w octagonLabels 6)
    (second : secondOctagon w (withoutLabels octagonLabels row.toFinset) = true) :
    twoRows w = true :=
  (List.any_eq_true (l := octagonRows w octagonLabels 6)
    (p := fun (r : List ℤ) => secondOctagon w (withoutLabels octagonLabels r.toFinset))).mpr
      ⟨row, first, second⟩

private theorem octagonRows_complete (w : ℤ → ℤ) (allowed : List ℤ) (a : Fin 8 → ℤ)
    (injective : Function.Injective a) (within : ∀ i, a i ∈ allowed)
    (range : ∀ i, 6 ≤ a i ∧ a i ≤ 21)
    (step : ∀ i : Fin 8, a i - w (a (i + 1)) = a (i + 2)) :
    List.ofFn a ∈ octagonRows w allowed (a 0) := by
  have h01 : a 1 ≠ a 0 := fun h => (by decide : (1 : Fin 8) ≠ 0) (injective h)
  have next_mem : a 1 ∈ allowed.erase (a 0) := (List.mem_erase_of_ne h01).mpr (within 1)
  have h0 : a 0 - w (a 1) = a 2 := step 0
  have h1 : a 1 - w (a 2) = a 3 := step 1
  have h2 : a 2 - w (a 3) = a 4 := step 2
  have h3 : a 3 - w (a 4) = a 5 := step 3
  have h4 : a 4 - w (a 5) = a 6 := step 4
  have h5 : a 5 - w (a 6) = a 7 := step 5
  have h6 : a 6 - w (a 7) = a 0 := step 6
  have h7 : a 7 - w (a 0) = a 1 := step 7
  have row : followRow w 6 (a 0) (a 1) = some (List.ofFn a) := by
    change followRow w 6 (a 0) (a 1) = some [a 0, a 1, a 2, a 3, a 4, a 5, a 6, a 7]
    simp only [followRow, h0, h1, h2, h3, h4, h5, range, true_and, ite_true, Option.map_some]
  have close : closesRow w (List.ofFn a) = true := by
    change (a 6 - w (a 7) == a 0 && a 7 - w (a 0) == a 1) = true
    simp [h6, h7]
  have within_all : (List.ofFn a).all allowed.contains = true := by
    apply List.all_eq_true.mpr
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact List.contains_iff_mem.mpr (within i)
  apply List.mem_filterMap.mpr
  refine ⟨a 1, next_mem, ?_⟩
  rw [row]
  apply Option.filter_some_pos
  simp only [close, within_all, List.nodup_ofFn.mpr injective, decide_true, Bool.and_self]

private theorem twoRows_complete (w : ℤ → ℤ) (e : Fin 2 × Fin 8 ≃ Fin 16)
    (agrees : ∀ v, w (octagonLabel e v) = rowWeight e v) : twoRows w = true := by
  let L := octagonLabel e
  have step (r : Fin 2) (i : Fin 8) : L (r, i) - w (L (r, i + 1)) = L (r, i + 2) := by
    rw [agrees (r, i + 1)]
    unfold rowWeight cycleWeight
    simp only [finRotate_symm_apply, finRotate_apply, add_sub_cancel_right, add_assoc, L]
    rw [show ((1 : Fin 8) + 1) = 2 by decide]
    change (label 5 e (r, i) : ℤ) - _ = (label 5 e (r, i + 2) : ℤ)
    simp only [label, Nat.cast_add, Nat.cast_ofNat]
    omega
  have labels (v : Fin 2 × Fin 8) : L v ∈ octagonLabels := by
    apply List.mem_toFinset.mp
    rw [← all_octagonLabels e]
    exact mem_map.mpr ⟨v, mem_univ _, rfl⟩
  have exists_label {x : ℤ} (hx : x ∈ octagonLabels) : ∃ v, L v = x := by
    have h := List.mem_toFinset.mpr hx
    rw [← all_octagonLabels e] at h
    simpa [L] using mem_map.mp h
  obtain ⟨⟨r, start⟩, hstart⟩ := exists_label (x := 6) (by decide)
  let rotated (r : Fin 2) (start i : Fin 8) := L (r, start + i)
  have injective (r : Fin 2) (start : Fin 8) : Function.Injective (rotated r start) := by
    intro i j h
    exact add_left_cancel (congrArg Prod.snd (L.injective h))
  have range (r : Fin 2) (start i : Fin 8) : 6 ≤ rotated r start i ∧ rotated r start i ≤ 21 := by
    change 6 ≤ (label 5 e (r, start + i) : ℤ) ∧ (label 5 e (r, start + i) : ℤ) ≤ 21
    have := (e (r, start + i)).isLt
    simp only [label]
    omega
  have recurrence (r : Fin 2) (start i : Fin 8) :
      rotated r start i - w (rotated r start (i + 1)) = rotated r start (i + 2) := by
    simpa only [rotated, add_assoc] using step r (start + i)
  let firstRow := List.ofFn (rotated r start)
  have first_found : firstRow ∈ octagonRows w octagonLabels 6 := by
    have h := octagonRows_complete w octagonLabels (rotated r start) (injective r start)
      (fun i => labels (r, start + i)) (range r start) (recurrence r start)
    simpa only [firstRow, rotated, add_zero, hstart] using h
  let remaining := withoutLabels octagonLabels firstRow.toFinset
  have remains_other (r' : Fin 2) (ne : r' ≠ r) (i : Fin 8) : L (r', i) ∈ remaining := by
    apply List.mem_filter.mpr
    refine ⟨labels (r', i), ?_⟩
    simp only [decide_eq_true_eq, List.mem_toFinset]
    intro h
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp h
    exact ne (congrArg Prod.fst (L.injective hj)).symm
  have exists_other : ∃ r' : Fin 2, r' ≠ r := by
    by_cases h : r = 0
    · exact ⟨1, by rw [h]; decide⟩
    · exact ⟨0, Ne.symm h⟩
  obtain ⟨r', hr'⟩ := exists_other
  have rem_ne : remaining ≠ [] := fun h => by simpa [h] using remains_other r' hr' 0
  apply twoRows_of_mem first_found
  change secondOctagon w remaining = true
  cases hrem : remaining with
  | nil => exact (rem_ne hrem).elim
  | cons first tail =>
    have first_mem : first ∈ remaining := by rw [hrem]; simp
    have fmem := (List.mem_filter.mp first_mem).1
    obtain ⟨⟨s, j⟩, hj⟩ := exists_label fmem
    have different : s ≠ r := by
      intro eq
      subst s
      have h : L (r, j) ∈ firstRow := by
        apply List.mem_ofFn.mpr
        have hindex : start + (j - start) = j := by rw [add_comm, sub_add_cancel]
        exact ⟨j - start, congrArg (fun i => L (r, i)) hindex⟩
      have not_in_row := (List.mem_filter.mp first_mem).2
      simp only [decide_eq_true_eq, List.mem_toFinset] at not_in_row
      exact not_in_row (hj ▸ h)
    have found := octagonRows_complete w remaining (rotated s j) (injective s j)
      (fun i => remains_other s different (j + i)) (range s j) (recurrence s j)
    have second_found : List.ofFn (rotated s j) ∈ octagonRows w (first :: tail) first := by
      simpa only [rotated, add_zero, hj, hrem] using found
    have nonempty := List.isEmpty_eq_false_iff_exists_mem.mpr ⟨_, second_found⟩
    change (!(octagonRows w (first :: tail) first).isEmpty) = true
    rw [nonempty]
    rfl

private theorem octagon_witness_in_search (e : Fin 2 × Fin 8 ≃ Fin 16)
    (bal : Balanced 5 e (rowWeight e)) (five : (magnitudes (rowWeight e)).card = 5)
    (fits : ∀ v, 0 < (rowWeight e v).natAbs ∧ (rowWeight e v).natAbs ≤ 5) :
    ∃ p ∈ sidePartitions, ∃ ks ∈ legalSignatures, twoRows (partitionWeight p ks) = true := by
  obtain ⟨p, hp, ks, hk, agrees⟩ := listed_weight_of_row e bal five fits
  exact ⟨p, hp, ks, hk, twoRows_complete _ e agrees⟩

private def hasOctagons (p : SidePartition) : Bool :=
  legalSignatures.any fun ks => twoRows (partitionWeight p ks)

private def labelBits (labels : List ℤ) : ℕ :=
  labels.foldr (fun x bits => 2 ^ x.toNat ||| bits) 0

-- Remove each label from the available bits as the recurrence visits it.
private def followRowBits (w : ℤ → ℤ) : ℕ → ℤ → ℤ → ℕ → Option (List ℤ)
  | 0, a, b, bits =>
    if bits.testBit a.toNat && (bits ^^^ 2 ^ a.toNat).testBit b.toNat then
      some [a, b]
    else none
  | n + 1, a, b, bits =>
    if bits.testBit a.toNat then
      (followRowBits w n b (a - w b) (bits ^^^ 2 ^ a.toNat)).map (a :: ·)
    else none

private theorem labelBits_hit {labels : List ℤ} {x : ℤ} (hx : x ∈ labels) :
    (labelBits labels).testBit x.toNat = true := by
  induction labels with
  | nil => simp at hx
  | cons a labels ih =>
    rw [labelBits, List.foldr_cons, Nat.testBit_or]
    rcases List.mem_cons.mp hx with rfl | hx
    · simp
    · change ((2 ^ a.toNat).testBit x.toNat || (labelBits labels).testBit x.toNat) = true
      simp [ih hx]

private theorem testBit_remove_other {a x : ℤ} {bits : ℕ}
    (ha : 0 ≤ a) (hx : 0 ≤ x) (ne : x ≠ a) :
    (bits ^^^ 2 ^ a.toNat).testBit x.toNat = bits.testBit x.toNat := by
  rw [Nat.testBit_xor, Nat.testBit_two_pow]
  have different : a.toNat ≠ x.toNat := by omega
  simp [different]

private theorem followRowBits_complete (w : ℤ → ℤ) (fuel : ℕ) (a b : ℤ) (bits : ℕ)
    (row : List ℤ) (found : followRow w fuel a b = some row) (distinct : row.Nodup)
    (nonneg : ∀ x ∈ row, 0 ≤ x) (available : ∀ x ∈ row, bits.testBit x.toNat = true) :
    followRowBits w fuel a b bits = some row := by
  induction fuel generalizing a b bits row with
  | zero =>
    simp only [followRow, Option.some.injEq] at found
    subst row
    have ha := nonneg a (by simp)
    have hb := nonneg b (by simp)
    have different : b ≠ a := fun eq => (List.nodup_cons.mp distinct).1 (by simp [eq])
    simp [followRowBits, available a (by simp), available b (by simp),
      testBit_remove_other ha hb different]
  | succ fuel ih =>
    rw [followRow] at found
    split at found
    · obtain ⟨tail, ht, rfl⟩ := Option.map_eq_some_iff.mp found
      have ha := nonneg a (by simp)
      obtain ⟨absent, nd⟩ := List.nodup_cons.mp distinct
      have remaining (x : ℤ) (hx : x ∈ tail) :
          (bits ^^^ 2 ^ a.toNat).testBit x.toNat = true := by
        have hx' := List.mem_cons_of_mem a hx
        rw [testBit_remove_other ha (nonneg x hx') (fun eq => absent (eq ▸ hx))]
        exact available x hx'
      simp only [followRowBits, available a (by simp), ↓reduceIte,
        ih _ _ _ _ ht nd (fun x hx => nonneg x (List.mem_cons_of_mem _ hx)) remaining,
        Option.map_some]
    · contradiction

private def octagonRowsBits (w : ℤ → ℤ) (allowed : List ℤ) (first : ℤ) : List (List ℤ) :=
  let bits := labelBits allowed
  (allowed.erase first).filterMap fun second =>
    (followRowBits w 6 first second bits).filter (closesRow w)

private theorem octagonRowsBits_complete {w : ℤ → ℤ} {allowed : List ℤ} {first : ℤ}
    {row : List ℤ} (nonneg : ∀ x ∈ allowed, 0 ≤ x)
    (found : row ∈ octagonRows w allowed first) : row ∈ octagonRowsBits w allowed first := by
  obtain ⟨b, hb, h⟩ := List.mem_filterMap.mp found
  obtain ⟨walk, accept⟩ := Option.filter_eq_some_iff.mp h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at accept
  obtain ⟨⟨closed, allowed_all⟩, distinct⟩ := accept
  have within (x : ℤ) (hx : x ∈ row) : x ∈ allowed :=
    List.contains_iff_mem.mp (List.all_eq_true.mp allowed_all x hx)
  exact List.mem_filterMap.mpr ⟨b, hb, Option.filter_eq_some_iff.mpr
    ⟨followRowBits_complete w 6 first b _ row walk distinct
      (fun x hx => nonneg x (within x hx)) (fun x hx => labelBits_hit (within x hx)), closed⟩⟩

private def twoRowsBits (w : ℤ → ℤ) : Bool :=
  (octagonRowsBits w octagonLabels 6).any fun row =>
    match withoutLabels octagonLabels row.toFinset with
    | [] => false
    | first :: tail => !(octagonRowsBits w (first :: tail) first).isEmpty

private theorem twoRowsBits_complete {w : ℤ → ℤ} (found : twoRows w = true) :
    twoRowsBits w = true := by
  have nonneg : ∀ x ∈ octagonLabels, 0 ≤ x := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hx
    exact Int.natCast_nonneg n
  obtain ⟨row, first, second⟩ := List.any_eq_true.mp found
  apply List.any_eq_true.mpr
  refine ⟨row, octagonRowsBits_complete nonneg first, ?_⟩
  cases rest : withoutLabels octagonLabels row.toFinset with
  | nil => simp [secondOctagon, rest] at second
  | cons a as =>
    have nonnegRest (x : ℤ) (hx : x ∈ a :: as) : 0 ≤ x :=
      nonneg x (List.mem_filter.mp (rest.symm ▸ hx)).1
    rw [rest, secondOctagon, Bool.not_eq_true'] at second
    obtain ⟨other, hother⟩ := List.isEmpty_eq_false_iff_exists_mem.mp second
    change (!(octagonRowsBits w (a :: as) a).isEmpty) = true
    rw [Bool.not_eq_true']
    exact List.isEmpty_eq_false_iff_exists_mem.mpr
      ⟨other, octagonRowsBits_complete nonnegRest hother⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 30000000 in
private theorem noOctagonRowsBits :
    (sidePartitions.any fun p =>
      legalSignatures.any fun ks => twoRowsBits (partitionWeight p ks)) = false := by
  -- Check each partition in a separate kernel declaration.
  simp only [sidePartitions, List.any_cons, List.any_nil, Bool.or_eq_false_iff, and_true]
  repeat' apply And.intro
  all_goals decide +kernel

private theorem noOctagonRows : sidePartitions.any hasOctagons = false := by
  apply Bool.eq_false_iff.mpr
  intro found
  obtain ⟨p, hp, h⟩ := List.any_eq_true.mp found
  obtain ⟨ks, hks, rows⟩ := List.any_eq_true.mp h
  have hit : (sidePartitions.any fun p =>
      legalSignatures.any fun ks => twoRowsBits (partitionWeight p ks)) = true :=
    List.any_eq_true.mpr ⟨p, hp, List.any_eq_true.mpr ⟨ks, hks, twoRowsBits_complete rows⟩⟩
  rw [noOctagonRowsBits] at hit
  exact Bool.noConfusion hit

/-- Feasibility at common length eight in the two-cycle, five-attachment case. -/
private def claim : Prop := 8 ∈ DDMOGFiveNodeFamilies.fiveNodeLengths 2

private theorem eight_not_mem : ¬ claim := by
  intro h
  obtain ⟨_, e, fits, bal, five⟩ := twoCycles_fiveNode_bounds.2 8 h (by decide)
  obtain ⟨p, hp, ks, hks, hrows⟩ := octagon_witness_in_search e bal five fits
  have has : hasOctagons p = true := List.any_eq_true.mpr ⟨ks, hks, hrows⟩
  have found : sidePartitions.any hasOctagons = true := List.any_eq_true.mpr ⟨p, hp, has⟩
  rw [noOctagonRows] at found
  exact Bool.noConfusion found

/-- The least common length of two directed cycles forming a five-node
difference distance magic ornament is ten. -/
theorem twoCycles_fiveNode_minimum :
    IsLeast (DDMOGFiveNodeFamilies.fiveNodeLengths 2) 10 := by
  refine ⟨twoCycles_fiveNode_bounds.1, ?_⟩
  intro L hL
  by_contra! h
  have hEight := (twoCycles_fiveNode_bounds.2 L hL h).1
  exact eight_not_mem (hEight ▸ hL : 8 ∈ DDMOGFiveNodeFamilies.fiveNodeLengths 2)

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeTwoCycles
