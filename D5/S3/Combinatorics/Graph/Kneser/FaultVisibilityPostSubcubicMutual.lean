/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubicMutual
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact mutual Kneser visibility on the post-subcubic interval. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityInterval
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

/-! Omega original.

The mutual part of Cicerone's Problem 1 (arXiv:2612.20000v1) on the interval
`(3 * n) / 2 < k + 10 ≤ 2 * n - 4` for `100 ≤ n`.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

open Finset DegreeTriple
open scoped BigOperators

noncomputable section

section ActiveTriples

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def ActiveTouchCap (c : ℕ) : Prop :=
  ∀ T : Finset V, T.card = 3 → (internal G T).card ≤ 1 → (touching G T).card ≤ c

private theorem active_triple_of_no_universal (hne : ∀ a, ¬G.IsUniversal a)
    (he : G.edgeFinset.card < 2 * Fintype.card V - 4) (a : V) :
    ∃ T : Finset V, T.card = 3 ∧ a ∈ T ∧ (internal G T).card ≤ 1 := by
  have hna : ¬ ∀ b, a ≠ b → G.Adj a b := hne a
  push Not at hna
  obtain ⟨b, hab, hnab⟩ := hna
  -- If neither endpoint has a second nonneighbor, their incidence sets
  -- are disjoint and each contains at least order minus two edges.
  have hex : ∃ c, a ≠ c ∧ b ≠ c ∧ (¬G.Adj a c ∨ ¬G.Adj b c) := by
    by_contra! hc
    have hcard (v : V) (hv : ∀ c, a ≠ c → b ≠ c → G.Adj v c) :
        Fintype.card V - 2 ≤ G.degree v := by
      rw [← G.card_neighborFinset_eq_degree]
      have hsub : univ \ ({a, b} : Finset V) ⊆ G.neighborFinset v := by
        intro c h
        have hn := (mem_sdiff.mp h).2
        exact (G.mem_neighborFinset v c).mpr (hv c
          (fun e => hn (by simp [← e])) (fun e => hn (by simp [← e])))
      have h := card_le_card hsub
      rwa [card_sdiff_of_subset (subset_univ _), card_univ, card_pair hab] at h
    have ha := hcard a (fun c hac hbc => (hc c hac hbc).1)
    have hb := hcard b (fun c hac hbc => (hc c hac hbc).2)
    have hd : Disjoint (G.incidenceFinset a) (G.incidenceFinset b) := by
      refine disjoint_left.mpr (fun e hea heb => ?_)
      rw [G.incidenceFinset_eq_filter, mem_filter] at hea heb
      have h := (Sym2.mem_and_mem_iff hab).mp ⟨hea.2, heb.2⟩
      exact hnab (SimpleGraph.mem_edgeFinset.mp (h ▸ hea.1))
    have hsub (v : V) : G.incidenceFinset v ⊆ G.edgeFinset := by
      rw [G.incidenceFinset_eq_filter]
      exact filter_subset _ _
    have hsum := card_le_card (union_subset (hsub a) (hsub b))
    rw [card_union_of_disjoint hd, G.card_incidenceFinset_eq_degree,
      G.card_incidenceFinset_eq_degree] at hsum
    omega
  obtain ⟨c, hac, hbc, hn⟩ := hex
  refine ⟨{a, b, c}, by simp [hab, hac, hbc], mem_insert_self _ _, ?_⟩
  rw [internal_triple_card G hab hac hbc, ite_eq_right hnab, Nat.zero_add]
  rcases hn with hn | hn <;> rw [ite_eq_right hn] <;> split_ifs <;> decide

private theorem degree_le_of_activeTouchCap {c : ℕ} (hcap : ActiveTouchCap G c)
    (he : G.edgeFinset.card < 2 * Fintype.card V - 4) (hne : ∀ a, ¬G.IsUniversal a) :
    ∀ a, G.degree a ≤ c := by
  intro a
  obtain ⟨T, hT, ha, hi⟩ := active_triple_of_no_universal G hne he a
  exact (degree_le_touching G ha).trans (hcap T hT hi)

private theorem universal_of_dense_activeTouchCap (hn : 100 ≤ Fintype.card V)
    (hdense : 3 * Fintype.card V - 7 ≤ 2 * G.edgeFinset.card)
    (he : G.edgeFinset.card < 2 * Fintype.card V - 4)
    (hcap : ActiveTouchCap G 8) : ∃ a, G.IsUniversal a := by
  by_contra! hne
  have hd := degree_le_of_activeTouchCap G hcap he hne
  let S : Finset V := {v | 2 < G.degree v}
  have hS : 16 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 2) G hd
    change 2 * G.edgeFinset.card ≤ Fintype.card V * 2 + (8 - 2) * S.card at h
    omega
  have hd' (a : V) : G.degree a ≤ 3 := by
    let U := S \ closedNeighbors G a
    have hU : 1 < U.card := by
      have h := card_sdiff_add_card_inter S (closedNeighbors G a)
      have hI := card_le_card (inter_subset_right (s₁ := S) (s₂ := closedNeighbors G a))
      rw [card_closedNeighbors] at hI
      have := hd a
      change U.card + (S ∩ closedNeighbors G a).card = S.card at h
      omega
    obtain ⟨b, hb, c, hc, hbc⟩ := one_lt_card.mp hU
    obtain ⟨hab, hnab⟩ := outside_closedNeighbors G (mem_sdiff.mp hb).2
    obtain ⟨hac, hnac⟩ := outside_closedNeighbors G (mem_sdiff.mp hc).2
    have hi := internal_triple_card G hab hac hbc
    simp only [hnab, hnac, ite_false, Nat.zero_add] at hi
    have hI : (internal G {a, b, c}).card ≤ 1 := by rw [hi]; split_ifs <;> decide
    have ht := touching_add_internal G hab hac hbc
    have h := hcap {a, b, c} (by simp [hab, hac, hbc]) hI
    have hb' := (mem_filter.mp (mem_sdiff.mp hb).1).2
    have hc' := (mem_filter.mp (mem_sdiff.mp hc).1).2
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b, hb, hab, _, hnab, _⟩ :=
    exists_outside_neighborhoods G S a a (by have := hd' a; omega)
  obtain ⟨c, hc, hac, hbc, hnac, hnbc⟩ :=
    exists_outside_neighborhoods G S a b (by have := hd' a; have := hd' b; omega)
  have hi : (internal G {a, b, c}).card = 0 := by
    simp [internal_triple_card G hab hac hbc, hnab, hnac, hnbc]
  have ht := touching_add_internal G hab hac hbc
  have h := hcap {a, b, c} (by simp [hab, hac, hbc]) (by omega)
  have hda := (mem_filter.mp ha).2
  have hdb := (mem_filter.mp hb).2
  have hdc := (mem_filter.mp hc).2
  omega

end ActiveTriples

end

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
