/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilitySix
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact mutual and outer Kneser visibility at order k + 6. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityBoundaryOrders
import Mathlib.Combinatorics.SimpleGraph.Sum

/-! Omega original.

At order `k + 6`, degree and incidence constraints on the omitted graph
bound mutual and outer fault-tolerant visibility. The complements of a
star and of a disjoint union of a four-vertex clique and a cycle attain
the respective bounds through the original shortest-path predicates.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

open Finset DegreeTriple
open scoped BigOperators

noncomputable section

section

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Bound the edge count using a degree cap and the number of vertices above a threshold. -/
theorem degree_sum_le_of_degree_le {low cap : ℕ} (hcap : ∀ v, G.degree v ≤ cap) :
    2 * G.edgeFinset.card ≤ Fintype.card V * low +
      (cap - low) * ({v | low < G.degree v} : Finset V).card := by
  classical
  let S : Finset V := univ.filter (fun v => low < G.degree v)
  have hsum : ∑ v, G.degree v ≤ ∑ v, (low + if v ∈ S then cap - low else 0) := by
    apply sum_le_sum
    intro v _
    by_cases hv : v ∈ S
    · simpa only [ite_eq_left hv] using (hcap v).trans (show cap ≤ low + (cap - low) by omega)
    · have hl : ¬low < G.degree v := by simpa [S] using hv
      simpa only [ite_eq_right hv, add_zero] using (show G.degree v ≤ low by omega)
  rw [G.sum_degrees_eq_twice_card_edges, sum_add_distrib, sum_ite, sum_const, sum_const_zero,
    add_zero, sum_const, card_univ, filter_mem_eq_inter, univ_inter] at hsum
  simpa [S, Nat.mul_comm] using hsum

/-- Select a vertex distinct from and nonadjacent to both given vertices. -/
theorem exists_outside_neighborhoods (S : Finset V) (a b : V)
    (hS : G.degree a + G.degree b + 2 < S.card) :
    ∃ c ∈ S, a ≠ c ∧ b ≠ c ∧ ¬G.Adj a c ∧ ¬G.Adj b c := by
  classical
  have hcard := card_union_le (closedNeighbors G a) (closedNeighbors G b)
  rw [card_closedNeighbors, card_closedNeighbors] at hcard
  obtain ⟨c, hc, hout⟩ := exists_mem_notMem_of_card_lt_card
    (show (closedNeighbors G a ∪ closedNeighbors G b).card < S.card by omega)
  have ha := outside_closedNeighbors G (a := a) (b := c) (fun h => hout (mem_union_left _ h))
  have hb := outside_closedNeighbors G (a := b) (b := c) (fun h => hout (mem_union_right _ h))
  exact ⟨c, hc, ha.1, hb.1, ha.2, hb.2⟩

end

variable {n : ℕ}

private theorem mutual_omissions_forbidden (k : ℕ) (hk : 60 ≤ k) (Y : Finset (Edge (k + 6)))
    (hcard : Y.card = (k + 6) - 2) : ¬ OmissionFeasible Y 2 k := by
  classical
  intro hY
  let G := omittedGraph Y
  have hd (v : Fin (k + 6)) : G.degree v ≤ 3 := by
    have h := incident_bound Y hY (meets_active_mutual (by omega) Y hcard) v
    rw [← omitted_degree] at h
    change G.degree v + (k + 1) ≤ Y.card at h
    omega
  let S : Finset (Fin (k + 6)) := {v | 2 ≤ G.degree v}
  have hS : 31 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 1) G hd
    rw [Fintype.card_fin, Nat.mul_one] at h
    change 2 * G.edgeFinset.card ≤ (k + 6) + (3 - 1) * S.card at h
    rw [omitted_card Y, hcard] at h
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b, hb, hab, _, hnab, _⟩ :=
    exists_outside_neighborhoods G S a a (by have haDegree := hd a; omega)
  obtain ⟨c, hc, hac, hbc, hnac, hnbc⟩ :=
    exists_outside_neighborhoods G S a b (by
      have haDegree := hd a
      have hbDegree := hd b
      omega)
  have hda : 2 ≤ G.degree a := (mem_filter.mp ha).2
  have hdb : 2 ≤ G.degree b := (mem_filter.mp hb).2
  have hdc : 2 ≤ G.degree c := (mem_filter.mp hc).2
  let T : Finset (Fin (k + 6)) := {a, b, c}
  have hT : T.card = 3 := by simp [T, hab, hac, hbc]
  have hi : (internal G T).card = 0 := by
    simpa [T, hnab, hnac, hnbc] using internal_triple_card G hab hac hbc
  have ht : (touching G T).card + (internal G T).card =
      G.degree a + G.degree b + G.degree c := touching_add_internal G hab hac hbc
  have haT : 2 + (Y ∩ pairs T).card ≤ 3 := by
    rw [← omitted_internal, show omittedGraph Y = G from rfl, hi]
    decide
  have hr := hY T hT haT
  have hcount := touching_count Y T
  change (touching G T).card + (residual Y T).card = Y.card at hcount
  omega

private theorem outer_omissions_forbidden (k : ℕ) (hk : 60 ≤ k) (Y : Finset (Edge (k + 6)))
    (hcard : Y.card = (k + 6) + 1) : ¬ OmissionFeasible Y 1 k := by
  classical
  intro hY
  have hchoose : Y.card < ((k + 6) - 1).choose 2 := by
    have he : k + 6 - 1 = (k + 4) + 1 := by omega
    rw [hcard, he, Nat.choose_succ_succ, Nat.choose_one_right,
      show k + 4 = (k + 3) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
    omega
  let G := omittedGraph Y
  have hd (v : Fin (k + 6)) : G.degree v ≤ 6 := by
    have h := incident_bound Y hY (meets_active_outer_next Y hchoose) v
    rw [← omitted_degree] at h
    change G.degree v + (k + 1) ≤ Y.card at h
    omega
  let S : Finset (Fin (k + 6)) := {v | 2 ≤ G.degree v}
  have hS : 14 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 1) G hd
    rw [Fintype.card_fin, Nat.mul_one] at h
    change 2 * G.edgeFinset.card ≤ (k + 6) + (6 - 1) * S.card at h
    rw [omitted_card Y, hcard] at h
    omega
  have : Nonempty (Fin (k + 6)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hmax (x : Fin (k + 6)) : G.degree x ≤ G.degree v :=
    hv ▸ G.degree_le_maxDegree x
  have hv3 : 3 ≤ G.degree v := by
    by_contra! hv3
    have hs : ∑ x, G.degree x ≤ ∑ _x : Fin (k + 6), 2 :=
      sum_le_sum (fun x _ => (hmax x).trans (by omega))
    rw [G.sum_degrees_eq_twice_card_edges, omitted_card Y, hcard] at hs
    simp at hs
    omega
  have hclosed : (closedNeighbors G v).card ≤ 7 := by
    rw [card_closedNeighbors]
    have := hd v
    omega
  let A := S \ closedNeighbors G v
  have hA : 7 ≤ A.card := by
    have he := card_sdiff_add_card_inter S (closedNeighbors G v)
    have hi := card_le_card (inter_subset_right (s₁ := S) (s₂ := closedNeighbors G v))
    change A.card + (S ∩ closedNeighbors G v).card = S.card at he
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨haS, hav⟩ := mem_sdiff.mp ha
  have hva := outside_closedNeighbors G hav
  obtain ⟨b, hbS, hab, hvb, hnvb, hinter⟩ :
      ∃ b ∈ S, a ≠ b ∧ v ≠ b ∧ ¬G.Adj v b ∧
        (if G.Adj a b then 1 else 0) + 4 ≤ G.degree v + 1 := by
    by_cases hv4 : 4 ≤ G.degree v
    · obtain ⟨b, hb, hba⟩ := exists_mem_notMem_of_card_lt_card
        (show ({a} : Finset (Fin (k + 6))).card < A.card by simp; omega)
      obtain ⟨hbS, hbv⟩ := mem_sdiff.mp hb
      have hvb := outside_closedNeighbors G hbv
      exact ⟨b, hbS, fun h => hba (by simp [h]), hvb.1, hvb.2, by split_ifs <;> omega⟩
    · have hd3 (x : Fin (k + 6)) : G.degree x ≤ 3 := (hmax x).trans (by omega)
      obtain ⟨b, hb, hvb, hab, hnvb, hnab⟩ :=
        exists_outside_neighborhoods G S v a (by
          have hvDegree := hd3 v
          have haDegree := hd3 a
          omega)
      refine ⟨b, hb, hab, hvb, hnvb, ?_⟩
      rw [ite_eq_right hnab]
      omega
  have hda : 2 ≤ G.degree a := (mem_filter.mp haS).2
  have hdb : 2 ≤ G.degree b := (mem_filter.mp hbS).2
  let T : Finset (Fin (k + 6)) := {a, b, v}
  have hT : T.card = 3 := by simp [T, hab, hva.1.symm, hvb.symm]
  have hi : (internal G T).card = if G.Adj a b then 1 else 0 := by
    have hnav : ¬G.Adj a v := fun h => hva.2 h.symm
    have hnbv : ¬G.Adj b v := fun h => hnvb h.symm
    simpa [T, hnav, hnbv] using internal_triple_card G hab hva.1.symm hvb.symm
  have ht : (touching G T).card + (internal G T).card =
      G.degree a + G.degree b + G.degree v := touching_add_internal G hab hva.1.symm hvb.symm
  have haT : 1 + (Y ∩ pairs T).card ≤ 3 := by
    rw [← omitted_internal, show omittedGraph Y = G from rfl, hi]
    split_ifs <;> decide
  have hr := hY T hT haT
  have hcount := touching_count Y T
  change (touching G T).card + (residual Y T).card = Y.card at hcount
  by_cases habAdj : G.Adj a b
  · rw [ite_eq_left habAdj] at hi hinter
    omega
  · rw [ite_eq_right habAdj] at hi hinter
    omega

private def splitVertices (n : ℕ) (hn : 7 ≤ n) : Fin 4 ⊕ Fin (n - 4) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (by omega))

private def cliqueCycleSum (m : ℕ) : SimpleGraph (Fin 4 ⊕ Fin m) :=
  (SimpleGraph.completeGraph (Fin 4)).sum (SimpleGraph.cycleGraph m)

private def cliqueCycle (n : ℕ) (hn : 7 ≤ n) : SimpleGraph (Fin n) :=
  (cliqueCycleSum (n - 4)).map (splitVertices n hn).toEmbedding

private theorem cycle_degree (m : ℕ) (hm : 3 ≤ m) (v : Fin m) :
    (SimpleGraph.cycleGraph m).degree v = 2 := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
  exact SimpleGraph.cycleGraph_degree_three_le

open scoped Classical in
private theorem sum_degree_inl (m : ℕ) (v : Fin 4) :
    (cliqueCycleSum m).degree (Sum.inl v) = 3 := by
  rw [← SimpleGraph.ncard_neighborSet, cliqueCycleSum, SimpleGraph.neighborSet_sum_inl,
    Set.ncard_image_of_injective _ Sum.inl_injective, SimpleGraph.ncard_neighborSet]
  simp

open scoped Classical in
private theorem sum_degree_inr (m : ℕ) (hm : 3 ≤ m) (v : Fin m) :
    (cliqueCycleSum m).degree (Sum.inr v) = 2 := by
  rw [← SimpleGraph.ncard_neighborSet, cliqueCycleSum, SimpleGraph.neighborSet_sum_inr,
    Set.ncard_image_of_injective _ Sum.inr_injective, SimpleGraph.ncard_neighborSet]
  exact cycle_degree m hm v

open scoped Classical in
private theorem cliqueCycle_degree (hn : 7 ≤ n) (v : Fin 4 ⊕ Fin (n - 4)) :
    (cliqueCycle n hn).degree (splitVertices n hn v) = (cliqueCycleSum (n - 4)).degree v := by
  have h := SimpleGraph.degree_map_apply (cliqueCycleSum (n - 4))
    (splitVertices n hn).toEmbedding v
  simp only [← SimpleGraph.ncard_neighborSet]
  change ((SimpleGraph.map (splitVertices n hn).toEmbedding (cliqueCycleSum (n - 4))).neighborSet
    ((splitVertices n hn).toEmbedding v)).ncard = _
  simpa only [← SimpleGraph.ncard_neighborSet] using h

open scoped Classical in
private theorem degree_inl (hn : 7 ≤ n) (v : Fin 4) :
    (cliqueCycle n hn).degree (splitVertices n hn (Sum.inl v)) = 3 :=
  (cliqueCycle_degree hn (Sum.inl v)).trans (sum_degree_inl _ v)

open scoped Classical in
private theorem degree_inr (hn : 7 ≤ n) (v : Fin (n - 4)) :
    (cliqueCycle n hn).degree (splitVertices n hn (Sum.inr v)) = 2 :=
  (cliqueCycle_degree hn (Sum.inr v)).trans (sum_degree_inr _ (by omega) v)

private theorem cliqueCycle_adj (hn : 7 ≤ n) (a b : Fin 4 ⊕ Fin (n - 4)) :
    (cliqueCycle n hn).Adj (splitVertices n hn a) (splitVertices n hn b) ↔
      (cliqueCycleSum (n - 4)).Adj a b :=
  SimpleGraph.map_adj_apply

open scoped Classical in
private theorem cliqueCycle_card (hn : 7 ≤ n) : (cliqueCycle n hn).edgeFinset.card = n + 2 := by
  let C := SimpleGraph.cycleGraph (n - 4)
  let K := SimpleGraph.completeGraph (Fin 4)
  have hC := C.sum_degrees_eq_twice_card_edges
  have hd (x : Fin (n - 4)) : C.degree x = 2 := cycle_degree _ (by omega) x
  simp only [hd, sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hC
  have hk : K.edgeFinset.card = 6 := by
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  rw [← SimpleGraph.card_edgeSet, Set.fintypeCard_eq_ncard]
  rw [cliqueCycle, SimpleGraph.edgeSet_map, Set.ncard_image_of_injective _
    (splitVertices n hn).toEmbedding.sym2Map.injective]
  have hKC : (cliqueCycleSum (n - 4)).edgeSet.ncard = (K.sum C).edgeFinset.card := by
    rw [← SimpleGraph.card_edgeSet, Set.fintypeCard_eq_ncard]
    rfl
  rw [hKC]
  have h := Fintype.card_congr (SimpleGraph.edgeSetSumEquiv (G := K) (H := C))
  simp only [Fintype.card_sum, SimpleGraph.card_edgeSet] at h
  omega

open scoped Classical in
private theorem cliqueCycle_touching (hn : 7 ≤ n) (T : Finset (Fin n)) (hT : T.card = 3)
    (ha : (internal (cliqueCycle n hn) T).card ≤ 2) :
    (touching (cliqueCycle n hn) T).card ≤ 7 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
  have hi := internal_triple_card (cliqueCycle n hn) hab hac hbc
  have ht := touching_add_internal (cliqueCycle n hn) hab hac hbc
  obtain ⟨a, rfl⟩ := (splitVertices n hn).surjective a
  obtain ⟨b, rfl⟩ := (splitVertices n hn).surjective b
  obtain ⟨c, rfl⟩ := (splitVertices n hn).surjective c
  simp only [ne_eq, Equiv.apply_eq_iff_eq] at hab hac hbc
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  all_goals simp only [degree_inl, degree_inr] at ht
  all_goals simp only [Sum.inl.injEq, Sum.inr.injEq] at hab hac hbc
  all_goals first | omega | simp_all [cliqueCycle_adj, cliqueCycleSum]

private theorem cliqueCycle_attains_omissions (k : ℕ) (hk : 1 ≤ k) :
    ∃ Y : Finset (Edge (k + 6)), Y.card = k + 8 ∧ OmissionFeasible Y 1 k := by
  classical
  have hn : 7 ≤ k + 6 := by omega
  let G := cliqueCycle (k + 6) hn
  let Y := graphOmissions G
  have hY : Y.card = k + 8 := by
    rw [graphOmissions_card, cliqueCycle_card]
  refine ⟨Y, hY, ?_⟩
  intro T hT ha
  change 1 + (Y ∩ pairs T).card ≤ 3 at ha
  rw [← omitted_internal, graphOmissions_roundtrip] at ha
  have haG : (internal G T).card ≤ 2 := by omega
  have htouch := cliqueCycle_touching hn T hT haG
  have hcount := touching_count Y T
  rw [graphOmissions_roundtrip] at hcount
  change (touching (cliqueCycle (k + 6) hn) T).card + _ = _ at hcount
  omega

private theorem mutual_six_upper (k : ℕ) (hk : 60 ≤ k) {X : Finset (Edge (k + 6))}
    (hX : MutualShortest X k) : X.card ≤ (k + 6).choose 2 - k - 5 := by
  have hb := budget_six_le (le_refl (k + 6))
  have hc := choose_ge_pred (n := k + 6) (by omega)
  by_contra! hlarge
  obtain ⟨Y, hY, hF⟩ := thin_to_omissions_of_budget (m := (k + 6) - 2)
    hb (by omega) X ((mutual_shortest_bridge X hb).mp hX) (by omega)
  exact mutual_omissions_forbidden k hk Y hY hF

private theorem outer_six_upper (k : ℕ) (hk : 60 ≤ k) {X : Finset (Edge (k + 6))}
    (hX : OuterShortest X k) : X.card ≤ (k + 6).choose 2 - k - 8 := by
  have hb := budget_six_le (le_refl (k + 6))
  have hc : k + 6 + 1 ≤ (k + 6).choose 2 := by
    have hc' := choose_ge_pred (n := k + 5) (by omega)
    change k + 6 + 1 ≤ ((k + 5) + 1).choose 2
    rw [Nat.choose_succ_succ, Nat.choose_one_right]
    change k + 6 + 1 ≤ k + 5 + (k + 5).choose 2
    omega
  by_contra! hlarge
  obtain ⟨Y, hY, hF⟩ := thin_to_omissions_of_budget (m := (k + 6) + 1)
    hb hc X ((outer_shortest_bridge X hb).mp hX) (by omega)
  exact outer_omissions_forbidden k hk Y hY hF

private theorem mutual_six_attains (k : ℕ) :
    ∃ X : Finset (Edge (k + 6)), X.card = (k + 6).choose 2 - k - 5 ∧ MutualShortest X k := by
  let v : Fin (k + 6) := ⟨0, by omega⟩
  let Y := graphOmissions (SimpleGraph.starGraph v)
  obtain ⟨hY, hF⟩ := star_attains_omissions (k := k) v (by omega)
  have hb := budget_six_le (le_refl (k + 6))
  refine ⟨univ \ Y, ?_, (mutual_shortest_bridge _ hb).mpr
    ((tripleFeasible_compl_of_budget hb Y).mpr hF)⟩
  rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, show Y.card = _ from hY]
  omega

private theorem outer_six_attains (k : ℕ) (hk : 1 ≤ k) :
    ∃ X : Finset (Edge (k + 6)), X.card = (k + 6).choose 2 - k - 8 ∧ OuterShortest X k := by
  obtain ⟨Y, hY, hF⟩ := cliqueCycle_attains_omissions k hk
  have hb := budget_six_le (le_refl (k + 6))
  refine ⟨univ \ Y, ?_, (outer_shortest_bridge _ hb).mpr
    ((tripleFeasible_compl_of_budget hb Y).mpr hF)⟩
  rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hY]
  omega

theorem mutual_six_exact (k : ℕ) (hk : 60 ≤ k) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 6)), X.card = q ∧ MutualShortest X k}
      ((k + 6).choose 2 - k - 5) :=
  ⟨mutual_six_attains k, by rintro _ ⟨X, rfl, hX⟩; exact mutual_six_upper k hk hX⟩

theorem outer_six_exact (k : ℕ) (hk : 60 ≤ k) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 6)), X.card = q ∧ OuterShortest X k}
      ((k + 6).choose 2 - k - 8) :=
  ⟨outer_six_attains k (by omega), by rintro _ ⟨X, rfl, hX⟩; exact outer_six_upper k hk hX⟩

end

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
