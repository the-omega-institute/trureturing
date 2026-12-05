/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeTwoCycles/BalanceBounds
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: none
   digest: Order and sign-class bounds for sixteen consecutive labels balancing five magnitudes. -/

import D5.S3.Combinatorics.EdgeLabeling.DDMOGThreeNodeOrnaments

/-! Bounds for the signed magnitude classes of the two length-eight cycles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeTwoCycles.BalanceBounds

open DDMOGThreeNodeOrnaments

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

end D5.S3.Combinatorics.EdgeLabeling.DDMOGFiveNodeTwoCycles.BalanceBounds
