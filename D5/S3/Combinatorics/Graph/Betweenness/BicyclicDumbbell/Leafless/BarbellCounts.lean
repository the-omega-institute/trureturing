/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/BarbellCounts
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Relate barbell degree and score comparisons to its pair counts. -/

import D5.S3.Combinatorics.Graph.Betweenness.MostafaPerfectReversal

open Finset MostafaPerfectReversal

namespace MostafaBarbell

noncomputable section
set_option linter.unusedSectionVars false
variable {V : Type*} [Fintype V] [LinearOrder V]

def crossDegree (u v : V) : Finset (V × V) :=
  {u,v} ×ˢ ((univ.erase u).erase v)

@[simp] theorem mem_crossDegree {u v : V} {p : V × V} :
    p ∈ crossDegree u v ↔ (p.1 = u ∨ p.1 = v) ∧ p.2 ≠ u ∧ p.2 ≠ v := by
  simp [crossDegree, and_comm]

private def ordered (p : V × V) : V × V := (min p.1 p.2, max p.1 p.2)

private theorem ordered_cases (p : V × V) :
    ordered p = p ∨ ordered p = (p.2, p.1) := by
  rcases le_total p.1 p.2 with h | h
  · exact Or.inl (by simp [ordered, min_eq_left h, max_eq_right h])
  · exact Or.inr (by simp [ordered, min_eq_right h, max_eq_left h])

private theorem ordered_inj {u v : V} {p q : V × V}
    (hp : p ∈ crossDegree u v) (hq : q ∈ crossDegree u v)
    (he : ordered p = ordered q) : p = q := by
  simp only [mem_crossDegree] at hp hq
  rcases ordered_cases p with h | h <;> rcases ordered_cases q with k | k
  · exact h.symm.trans (he.trans k)
  · have e := congrArg Prod.fst (h.symm.trans (he.trans k))
    exact (hp.1.elim (fun r => hq.2.1 (e.symm.trans r)) (fun r => hq.2.2 (e.symm.trans r))).elim
  · have e := congrArg Prod.snd (h.symm.trans (he.trans k))
    exact (hp.1.elim (fun r => hq.2.1 (e.symm.trans r)) (fun r => hq.2.2 (e.symm.trans r))).elim
  · have e := h.symm.trans (he.trans k)
    exact Prod.ext (congrArg Prod.snd e) (congrArg Prod.fst e)

private theorem comparison_ordered (d : V → ℕ) (b : V → ℚ) (p : V × V) :
    comparison d b (ordered p) = comparison d b p := by
  rcases ordered_cases p with h | h
  · rw [h]
  · rw [h]
    simp only [comparison]
    ring

variable {d : V → ℕ} {b : V → ℚ} {u v : V}

private theorem crossDegree_comparison (hu : d u = 3) (hv : d v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → d x = 2) {p : V × V}
    (hp : p ∈ crossDegree u v) :
    comparison d b p = b p.1 - b p.2 := by
  obtain ⟨h, hx, hy⟩ := mem_crossDegree.mp hp
  have hd : d p.1 = 3 := h.elim (· ▸ hu) (· ▸ hv)
  norm_num [comparison, hd, htwo _ hx hy]

private theorem count_profile (hu : d u = 3) (hv : d v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → d x = 2)
    (P : ℚ → Prop) [DecidablePred P] (hP : ¬ P 0) :
    (pairs.filter fun p => P (comparison d b p)).card =
      ((crossDegree u v).filter fun p => P (b p.1 - b p.2)).card := by
  symm
  apply card_bij (fun p _ => ordered p)
  · intro p hp
    obtain ⟨hpc, hpb⟩ := mem_filter.mp hp
    have hne : p.1 ≠ p.2 := by
      rcases (mem_crossDegree.mp hpc).1 with h | h
      · exact fun e => (mem_crossDegree.mp hpc).2.1 (e.symm.trans h)
      · exact fun e => (mem_crossDegree.mp hpc).2.2 (e.symm.trans h)
    refine mem_filter.mpr ⟨?_, ?_⟩
    · simp only [pairs, mem_filter, mem_univ, true_and]
      rcases lt_or_gt_of_ne hne with h | h
      · simpa [ordered, min_eq_left h.le, max_eq_right h.le] using h
      · simpa [ordered, min_eq_right h.le, max_eq_left h.le] using h
    · rwa [comparison_ordered, crossDegree_comparison hu hv htwo hpc]
  · intro p hp q hq he
    exact ordered_inj (mem_filter.mp hp).1 (mem_filter.mp hq).1 he
  · intro q hq
    obtain ⟨hqord, hqP⟩ := mem_filter.mp hq
    have hlt : q.1 < q.2 := (mem_filter.mp hqord).2
    have hne : d q.1 ≠ d q.2 := by
      intro he
      apply hP
      simpa [comparison, he] using hqP
    have hhub (x : V) (hx : x = u ∨ x = v) : d x = 3 :=
      hx.elim (· ▸ hu) (· ▸ hv)
    by_cases hx : q.1 = u ∨ q.1 = v
    · have hy : ¬ (q.2 = u ∨ q.2 = v) := fun hy => hne ((hhub _ hx).trans (hhub _ hy).symm)
      have hc : q ∈ crossDegree u v := mem_crossDegree.mpr ⟨hx, not_or.mp hy⟩
      refine ⟨q, mem_filter.mpr ⟨hc, ?_⟩, ?_⟩
      · rwa [← crossDegree_comparison hu hv htwo hc]
      · exact Prod.ext (min_eq_left hlt.le) (max_eq_right hlt.le)
    · have hy : q.2 = u ∨ q.2 = v := by
        by_contra hn
        exact hne ((htwo _ (not_or.mp hx).1 (not_or.mp hx).2).trans
          (htwo _ (not_or.mp hn).1 (not_or.mp hn).2).symm)
      let p := (q.2,q.1)
      have hc : p ∈ crossDegree u v := mem_crossDegree.mpr ⟨hy, not_or.mp hx⟩
      have ho : ordered p = q := Prod.ext (min_eq_right hlt.le) (max_eq_left hlt.le)
      refine ⟨p, mem_filter.mpr ⟨hc, ?_⟩, ho⟩
      rwa [← crossDegree_comparison hu hv htwo hc, ← comparison_ordered, ho]

theorem count_concordant (hu : d u = 3) (hv : d v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → d x = 2) :
    concordant d b = ((crossDegree u v).filter fun p => b p.2 < b p.1).card := by
  simpa only [concordant, sub_pos] using count_profile (b := b) hu hv htwo (0 < ·) (by simp)

theorem count_discordant (hu : d u = 3) (hv : d v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → d x = 2) :
    discordant d b = ((crossDegree u v).filter fun p => b p.1 < b p.2).card := by
  simpa only [discordant, sub_neg] using count_profile (b := b) hu hv htwo (· < 0) (by simp)

theorem concordant_ge_of_subset (hu : d u = 3) (hv : d v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → d x = 2) (s : Finset (V × V))
    (hs : s ⊆ crossDegree u v) (hb : ∀ p ∈ s, b p.2 < b p.1) :
    s.card ≤ concordant d b := by
  rw [count_concordant hu hv htwo]
  exact card_le_card (fun p hp => mem_filter.mpr ⟨hs hp, hb p hp⟩)

theorem counts_of_uniform_scores (huv : u ≠ v) (hu : d u = 3) (hv : d v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → d x = 2)
    (s : Finset V) (hs : s ⊆ (univ.erase u).erase v)
    (hlo : ∀ p ∈ crossDegree u v, p.2 ∈ s → b p.2 < b p.1)
    (hhi : ∀ p ∈ crossDegree u v, p.2 ∉ s → b p.1 < b p.2) :
    concordant d b = 2 * s.card ∧ discordant d b = 2 * (Fintype.card V - 2 - s.card) := by
  classical
  let t := (univ.erase u).erase v
  have hc : (crossDegree u v).filter (fun p => b p.2 < b p.1) = {u,v} ×ˢ s := by
    ext p
    rw [mem_filter, mem_product]
    constructor
    · intro h
      have hp : p.1 ∈ ({u,v} : Finset V) ∧ p.2 ∈ t := mem_product.mp h.1
      refine ⟨hp.1, ?_⟩
      by_contra hn
      exact (lt_asymm h.2 (hhi p h.1 hn)).elim
    · intro h
      have hp : p ∈ crossDegree u v := mem_product.mpr ⟨h.1, hs h.2⟩
      exact ⟨hp, hlo p hp h.2⟩
  have hd : (crossDegree u v).filter (fun p => b p.1 < b p.2) = {u,v} ×ˢ (t \ s) := by
    ext p
    rw [mem_filter, mem_product, mem_sdiff]
    constructor
    · intro h
      have hp : p.1 ∈ ({u,v} : Finset V) ∧ p.2 ∈ t := mem_product.mp h.1
      exact ⟨hp.1, hp.2, fun h' => (lt_asymm h.2 (hlo p h.1 h')).elim⟩
    · intro h
      have hp : p ∈ crossDegree u v := mem_product.mpr ⟨h.1,h.2.1⟩
      exact ⟨hp, hhi p hp h.2.2⟩
  have hmem : v ∈ (univ : Finset V).erase u := by simp [huv.symm]
  have ht : t.card = Fintype.card V - 2 := by simp [t, card_erase_of_mem hmem, Nat.sub_sub]
  rw [count_concordant hu hv htwo, count_discordant hu hv htwo, hc, hd, card_product,
    card_product, card_sdiff_of_subset (show s ⊆ t from hs), ht]
  simp [huv]

theorem crossDegree_card (huv : u ≠ v) :
    (crossDegree u v).card = 2 * (Fintype.card V - 2) := by
  have hm : v ∈ (univ : Finset V).erase u := by simp [huv.symm]
  simp [crossDegree, huv, card_erase_of_mem hm, Nat.sub_sub]

theorem count_total_le (huv : u ≠ v) (hu : d u = 3) (hv : d v = 3)
    (htwo : ∀ x, x ≠ u → x ≠ v → d x = 2) :
    concordant d b + discordant d b ≤ 2 * (Fintype.card V - 2) := by
  rw [count_concordant hu hv htwo, count_discordant hu hv htwo, ← crossDegree_card huv]
  rw [← card_union_of_disjoint]
  · exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  · exact disjoint_filter.mpr (fun _ _ h k => (lt_asymm h k).elim)

theorem strict_count_of_eight_lt (hn : 10 ≤ Fintype.card V)
    (htotal : concordant d b + discordant d b ≤ 2 * (Fintype.card V - 2))
    (hC : 8 < concordant d b) :
    4 * discordant d b < (Fintype.card V - 6) * concordant d b := by
  have hmul := Nat.mul_lt_mul_of_pos_left hC (show 0 < Fintype.card V - 2 by omega)
  rw [show Fintype.card V - 2 = (Fintype.card V - 6) + 4 by omega] at hmul
  simp only [Nat.add_mul] at hmul
  omega

end
end MostafaBarbell
