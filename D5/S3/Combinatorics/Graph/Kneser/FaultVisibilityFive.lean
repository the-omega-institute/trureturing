/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityFive
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityFive
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact mutual and outer Kneser visibility at order k + 5. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilitySix
import D5.S3.Combinatorics.Graph.Coloring.YoshidaTargetRamsey
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.ConstructionParameters

/-! Omega original.

At order `n = k + 5` with `60 ≤ k`, degree and incidence constraints on the
omitted graph give the mutual and outer upper bounds. For mutual attainment
we omit a full star, so the selected pairs form a clique on `n - 1` ground
vertices. This is the construction in Serafino Cicerone,
*Co-degree conditions for fault-tolerant mutual-visibility problems in graphs
of diameter two*, [Proposition 6.7(i)](https://arxiv.org/html/2612.20000v1#S6.Thmtheorem7)
with clique size `n - 1`. For outer attainment we omit two disjoint
four-vertex cliques and a cycle on the remaining vertices.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility

open Finset DegreeTriple
open scoped BigOperators

noncomputable section

private theorem budget_five (k : ℕ) :
    k + 1 + (commonNeighborCount (k + 5) - (k + 1)) = commonNeighborCount (k + 5) := by
  have h := choose_ge_pred (n := k + 2) (by omega)
  rw [commonNeighborCount, show k + 5 - 3 = k + 2 by omega]
  omega

private theorem exists_nonneighbor {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) (a : Fin n) (hS : G.degree a + 1 < S.card) :
    ∃ b ∈ S, a ≠ b ∧ ¬G.Adj a b := by
  obtain ⟨b, hb, hout⟩ := exists_mem_notMem_of_card_lt_card
    (show (closedNeighbors G a).card < S.card by rwa [card_closedNeighbors])
  exact ⟨b, hb, outside_closedNeighbors G hout⟩

open scoped Classical in
private theorem omission_touching_bound {n t k : ℕ} (Y : Finset (Edge n))
    (hY : OmissionFeasible Y t k) {T : Finset (Fin n)} (hT : T.card = 3)
    (ha : t + (DegreeTriple.internal (omittedGraph Y) T).card ≤ 3) :
    (touching (omittedGraph Y) T).card + (k + 1) ≤ Y.card := by
  rw [omitted_internal] at ha
  have hr := hY T hT ha
  have ht := touching_count Y T
  omega

private theorem mutual_five_omissions_forbidden (k : ℕ) (hk : 60 ≤ k)
    (Y : Finset (Edge (k + 5))) (hcard : Y.card = k + 5 - 2) :
    ¬ OmissionFeasible Y 2 k := by
  classical
  intro hY
  let G := omittedGraph Y
  have hd (v : Fin (k + 5)) : G.degree v ≤ 2 := by
    have h := incident_bound Y hY (meets_active_mutual (by omega) Y hcard) v
    rw [← omitted_degree] at h
    change G.degree v + (k + 1) ≤ Y.card at h
    omega
  let S : Finset (Fin (k + 5)) := {v | 1 < G.degree v}
  have hS : k + 5 - 4 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 1) G hd
    rw [Fintype.card_fin] at h
    change 2 * G.edgeFinset.card ≤ (k + 5) * 1 + (2 - 1) * S.card at h
    rw [omitted_card Y, hcard] at h
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨b, hb, hab, hnab⟩ := exists_nonneighbor G S a (by have := hd a; omega)
  obtain ⟨c, hc, hac, hbc, hnac, hnbc⟩ :=
    exists_outside_neighborhoods G S a b (by have := hd a; have := hd b; omega)
  have hda := (mem_filter.mp ha).2
  have hdb := (mem_filter.mp hb).2
  have hdc := (mem_filter.mp hc).2
  let T : Finset (Fin (k + 5)) := {a, b, c}
  have hT : T.card = 3 := by simp [T, hab, hac, hbc]
  have hi : (DegreeTriple.internal G T).card = 0 := by
    simpa [T, hnab, hnac, hnbc] using internal_triple_card G hab hac hbc
  have ht : (touching G T).card + (DegreeTriple.internal G T).card =
      G.degree a + G.degree b + G.degree c := touching_add_internal G hab hac hbc
  have hbnd := omission_touching_bound Y hY hT (by rw [hi]; decide)
  change (touching G T).card + (k + 1) ≤ Y.card at hbnd
  omega

private theorem mutual_five_upper (k : ℕ) (hk : 60 ≤ k) {X : Finset (Edge (k + 5))}
    (hX : MutualShortest X k) : X.card ≤ (k + 5).choose 2 - k - 4 := by
  have hc := choose_ge_pred (n := k + 5) (by omega)
  by_contra! hlarge
  obtain ⟨Y, hY, hF⟩ := thin_to_omissions_of_budget (m := k + 5 - 2)
    (budget_five k) (by omega) X ((mutual_shortest_bridge X (budget_five k)).mp hX) (by omega)
  exact mutual_five_omissions_forbidden k hk Y hY hF

private theorem mutual_five_attains (k : ℕ) :
    ∃ X : Finset (Edge (k + 5)), X.card = (k + 5).choose 2 - k - 4 ∧ MutualShortest X k := by
  let v : Fin (k + 5) := ⟨0, by omega⟩
  let Y := graphOmissions (SimpleGraph.starGraph v)
  obtain ⟨hY, hF⟩ := star_attains_omissions (k := k) v (le_refl _)
  refine ⟨univ \ Y, ?_, (mutual_shortest_bridge _ (budget_five k)).mpr
    ((tripleFeasible_compl_of_budget (budget_five k) Y).mpr hF)⟩
  rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, show Y.card = _ from hY]
  omega

theorem mutual_five_exact (k : ℕ) (hk : 60 ≤ k) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 5)), X.card = q ∧ MutualShortest X k}
      ((k + 5).choose 2 - k - 4) :=
  ⟨mutual_five_attains k, by rintro _ ⟨X, rfl, hX⟩; exact mutual_five_upper k hk hX⟩

open scoped Classical in
private theorem outer_triple_degree_bound {k : ℕ} (Y : Finset (Edge (k + 5)))
    (hY : OmissionFeasible Y 1 k) (hcard : Y.card = k + 8)
    {a b c : Fin (k + 5)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hI : (DegreeTriple.internal (omittedGraph Y) {a, b, c}).card ≤ 2) :
    (omittedGraph Y).degree a + (omittedGraph Y).degree b + (omittedGraph Y).degree c ≤
      7 + (DegreeTriple.internal (omittedGraph Y) {a, b, c}).card := by
  have hT : ({a, b, c} : Finset (Fin (k + 5))).card = 3 := by simp [hab, hac, hbc]
  have h := omission_touching_bound Y hY hT (by omega)
  have ht := touching_add_internal (omittedGraph Y) hab hac hbc
  omega

private theorem outer_five_omissions_forbidden (k : ℕ) (hk : 60 ≤ k)
    (Y : Finset (Edge (k + 5))) (hcard : Y.card = k + 8) : ¬ OmissionFeasible Y 1 k := by
  classical
  intro hY
  have hchoose : Y.card < (k + 5 - 1).choose 2 := by
    have h := choose_ge_pred (n := k + 3) (by omega)
    rw [show k + 5 - 1 = (k + 3) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
    change Y.card < k + 3 + (k + 3).choose 2
    omega
  let G := omittedGraph Y
  have hd7 (v : Fin (k + 5)) : G.degree v ≤ 7 := by
    have h := incident_bound Y hY (meets_active_outer_next Y hchoose) v
    rw [← omitted_degree] at h
    change G.degree v + (k + 1) ≤ Y.card at h
    omega
  let S : Finset (Fin (k + 5)) := {v | 1 < G.degree v}
  have hS12 : 12 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 1) G hd7
    rw [Fintype.card_fin] at h
    change 2 * G.edgeFinset.card ≤ (k + 5) * 1 + (7 - 1) * S.card at h
    rw [omitted_card Y, hcard] at h
    omega
  have hd5 (a : Fin (k + 5)) : G.degree a ≤ 5 := by
    obtain ⟨b, hb, hab, hnab⟩ := exists_nonneighbor G S a (by have := hd7 a; omega)
    obtain ⟨c, _, hac, hbc, hnac, hnbc⟩ :=
      exists_outside_neighborhoods G univ a b (by
        rw [card_univ, Fintype.card_fin]
        have := hd7 a
        have := hd7 b
        omega)
    have hi : (DegreeTriple.internal G {a, b, c}).card = 0 := by
      simpa [hnab, hnac, hnbc] using internal_triple_card G hab hac hbc
    have h := outer_triple_degree_bound Y hY hcard hab hac hbc (by
      rw [show omittedGraph Y = G from rfl, hi]
      decide)
    change G.degree a + G.degree b + G.degree c ≤ 7 +
      (DegreeTriple.internal G {a, b, c}).card at h
    have hdb := (mem_filter.mp hb).2
    omega
  have hS18 : 18 ≤ S.card := by
    have h := degree_sum_le_of_degree_le (low := 1) G hd5
    rw [Fintype.card_fin] at h
    change 2 * G.edgeFinset.card ≤ (k + 5) * 1 + (5 - 1) * S.card at h
    rw [omitted_card Y, hcard] at h
    omega
  have hd3 (a : Fin (k + 5)) : G.degree a ≤ 3 := by
    obtain ⟨b, hb, hab, hnab⟩ := exists_nonneighbor G S a (by have := hd5 a; omega)
    obtain ⟨c, hc, hac, hbc, hnac, hnbc⟩ :=
      exists_outside_neighborhoods G S a b (by have := hd5 a; have := hd5 b; omega)
    have hi : (DegreeTriple.internal G {a, b, c}).card = 0 := by
      simpa [hnab, hnac, hnbc] using internal_triple_card G hab hac hbc
    have h := outer_triple_degree_bound Y hY hcard hab hac hbc (by
      rw [show omittedGraph Y = G from rfl, hi]
      decide)
    change G.degree a + G.degree b + G.degree c ≤ 7 +
      (DegreeTriple.internal G {a, b, c}).card at h
    have hdb := (mem_filter.mp hb).2
    have hdc := (mem_filter.mp hc).2
    omega
  let A : Finset (Fin (k + 5)) := {v | 2 < G.degree v}
  have hA : 6 ≤ A.card := by
    have h := degree_sum_le_of_degree_le (low := 2) G hd3
    rw [Fintype.card_fin] at h
    change 2 * G.edgeFinset.card ≤ (k + 5) * 2 + (3 - 2) * A.card at h
    rw [omitted_card Y, hcard] at h
    omega
  obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨b, hb, hab, hnab⟩ := exists_nonneighbor G A a (by have := hd3 a; omega)
  obtain ⟨c, hc, hout⟩ := exists_mem_notMem_of_card_lt_card
    (show (insert b (closedNeighbors G a)).card < A.card by
      have h := card_insert_le b (closedNeighbors G a)
      rw [card_closedNeighbors] at h
      have := hd3 a
      omega)
  have ⟨hac, hnac⟩ := outside_closedNeighbors G (a := a) (b := c)
    (fun h => hout (mem_insert_of_mem h))
  have hbc : b ≠ c := fun he => hout (he ▸ mem_insert_self _ _)
  have hi : (DegreeTriple.internal G {a, b, c}).card ≤ 1 := by
    rw [internal_triple_card G hab hac hbc, ite_eq_right hnab, ite_eq_right hnac]
    split_ifs <;> decide
  have h := outer_triple_degree_bound Y hY hcard hab hac hbc (by
    rw [show omittedGraph Y = G from rfl]
    omega)
  change G.degree a + G.degree b + G.degree c ≤
    7 + (DegreeTriple.internal G {a, b, c}).card at h
  have hda := (mem_filter.mp ha).2
  have hdb := (mem_filter.mp hb).2
  have hdc := (mem_filter.mp hc).2
  omega

private theorem outer_five_upper (k : ℕ) (hk : 60 ≤ k) {X : Finset (Edge (k + 5))}
    (hX : OuterShortest X k) : X.card ≤ (k + 5).choose 2 - k - 9 := by
  have hc : k + 8 ≤ (k + 5).choose 2 := by
    have h := choose_ge_pred (n := k + 4) (by omega)
    rw [show k + 5 = (k + 4) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right]
    change k + 8 ≤ k + 4 + (k + 4).choose 2
    omega
  by_contra! hlarge
  obtain ⟨Y, hY, hF⟩ := thin_to_omissions_of_budget (m := k + 8)
    (budget_five k) hc X ((outer_shortest_bridge X (budget_five k)).mp hX) (by omega)
  exact outer_five_omissions_forbidden k hk Y hY hF

private abbrev cliqueFour : SimpleGraph (Fin 4) := SimpleGraph.completeGraph (Fin 4)

private def twoCliquesCycleSum (m : ℕ) :
    SimpleGraph ((Fin 4 ⊕ Fin 4) ⊕ Fin (m + 3)) :=
  (cliqueFour.sum cliqueFour).sum (SimpleGraph.cycleGraph (m + 3))

private def splitFiveVertices (n : ℕ) (hn : 11 ≤ n) :
    (Fin 4 ⊕ Fin 4) ⊕ Fin (n - 11 + 3) ≃ Fin n :=
  (Equiv.sumCongr finSumFinEquiv (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (by omega)))

private def twoCliquesCycle (n : ℕ) (hn : 11 ≤ n) : SimpleGraph (Fin n) :=
  (twoCliquesCycleSum (n - 11)).map (splitFiveVertices n hn)

private def twoCliquesCycleIso {n : ℕ} (hn : 11 ≤ n) :
    twoCliquesCycleSum (n - 11) ≃g twoCliquesCycle n hn :=
  SimpleGraph.Iso.map (splitFiveVertices n hn) _

open scoped Classical in
private theorem twoCliquesCycle_card {n : ℕ} (hn : 11 ≤ n) :
    (twoCliquesCycle n hn).edgeFinset.card = n + 4 := by
  rw [← (twoCliquesCycleIso hn).card_edgeFinset_eq, ← SimpleGraph.card_edgeSet,
    Set.fintypeCard_eq_ncard, twoCliquesCycleSum, Coloring.YoshidaTargetRamsey.sum_edgeCount,
    Coloring.YoshidaTargetRamsey.sum_edgeCount]
  have hK : cliqueFour.edgeSet.ncard = 6 := by
    rw [← Set.fintypeCard_eq_ncard, SimpleGraph.card_edgeSet,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hC : (SimpleGraph.cycleGraph (n - 11 + 3)).edgeSet.ncard = n - 11 + 3 := by
    rw [← Nat.card_coe_set_eq, UnicyclicMinimization.Score.edgeCount_cycle]
  omega

open scoped Classical in
private theorem twoCliquesCycle_degree_left {n : ℕ} (hn : 11 ≤ n) (v : Fin 4 ⊕ Fin 4) :
    (twoCliquesCycle n hn).degree (twoCliquesCycleIso hn (Sum.inl v)) = 3 := by
  rw [(twoCliquesCycleIso hn).degree_eq, ← SimpleGraph.ncard_neighborSet, twoCliquesCycleSum,
    SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective]
  rcases v with v | v
  · rw [SimpleGraph.neighborSet_sum_inl, Set.ncard_image_of_injective _ Sum.inl_injective,
      SimpleGraph.ncard_neighborSet]
    simp
  · rw [SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
      SimpleGraph.ncard_neighborSet]
    simp

open scoped Classical in
private theorem twoCliquesCycle_degree_right {n : ℕ} (hn : 11 ≤ n) (v : Fin (n - 11 + 3)) :
    (twoCliquesCycle n hn).degree (twoCliquesCycleIso hn (Sum.inr v)) = 2 := by
  rw [(twoCliquesCycleIso hn).degree_eq, ← SimpleGraph.ncard_neighborSet, twoCliquesCycleSum,
    SimpleGraph.neighborSet_sum_inr, Set.ncard_image_of_injective _ Sum.inr_injective,
    SimpleGraph.ncard_neighborSet]
  exact SimpleGraph.cycleGraph_degree_three_le

open scoped Classical in
private theorem twoCliquesCycle_touching {n : ℕ} (hn : 11 ≤ n) (T : Finset (Fin n))
    (hT : T.card = 3) : (touching (twoCliquesCycle n hn) T).card ≤ 8 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hT
  let e := twoCliquesCycleIso hn
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨b, rfl⟩ := e.surjective b
  obtain ⟨c, rfl⟩ := e.surjective c
  dsimp only [e] at hab hac hbc ⊢
  have ht := touching_add_internal (twoCliquesCycle n hn) hab hac hbc
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c
  all_goals simp only [twoCliquesCycle_degree_left, twoCliquesCycle_degree_right] at ht
  all_goals try omega
  -- With three vertices in the two clique components, two share a component.
  have hi := internal_triple_card (twoCliquesCycle n hn) hab hac hbc
  have hab' : a ≠ b := fun h => hab (by rw [h])
  have hac' : a ≠ c := fun h => hac (by rw [h])
  have hbc' : b ≠ c := fun h => hbc (by rw [h])
  have hadj (x y : Fin 4 ⊕ Fin 4) :
      (twoCliquesCycle n hn).Adj (twoCliquesCycleIso hn (Sum.inl x))
          (twoCliquesCycleIso hn (Sum.inl y)) ↔ (cliqueFour.sum cliqueFour).Adj x y := by
    rw [(twoCliquesCycleIso hn).map_rel_iff]
    rfl
  simp only [hadj] at hi
  have hp : (cliqueFour.sum cliqueFour).Adj a b ∨
      (cliqueFour.sum cliqueFour).Adj a c ∨ (cliqueFour.sum cliqueFour).Adj b c := by
    rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
      simp_all [SimpleGraph.sum]
  rcases hp with hp | hp | hp <;> simp only [ite_eq_left hp] at hi <;> omega

private theorem outer_five_attains_omissions (k : ℕ) (hk : 60 ≤ k) :
    ∃ Y : Finset (Edge (k + 5)), Y.card = k + 9 ∧ OmissionFeasible Y 1 k := by
  classical
  have hn : 11 ≤ k + 5 := by omega
  let G := twoCliquesCycle (k + 5) hn
  let Y := graphOmissions G
  have hY : Y.card = k + 9 := by rw [graphOmissions_card, twoCliquesCycle_card]
  refine ⟨Y, hY, ?_⟩
  intro T hT _
  have ht := twoCliquesCycle_touching hn T hT
  have hcount := touching_count Y T
  rw [graphOmissions_roundtrip] at hcount
  change (touching (twoCliquesCycle (k + 5) hn) T).card + _ = _ at hcount
  omega

private theorem outer_five_attains (k : ℕ) (hk : 60 ≤ k) :
    ∃ X : Finset (Edge (k + 5)), X.card = (k + 5).choose 2 - k - 9 ∧ OuterShortest X k := by
  obtain ⟨Y, hY, hF⟩ := outer_five_attains_omissions k hk
  refine ⟨univ \ Y, ?_, (outer_shortest_bridge _ (budget_five k)).mpr
    ((tripleFeasible_compl_of_budget (budget_five k) Y).mpr hF)⟩
  rw [card_sdiff_of_subset (subset_univ _), card_all_pairs, hY]
  omega

theorem outer_five_exact (k : ℕ) (hk : 60 ≤ k) :
    IsGreatest {q : ℕ | ∃ X : Finset (Edge (k + 5)), X.card = q ∧ OuterShortest X k}
      ((k + 5).choose 2 - k - 9) :=
  ⟨outer_five_attains k hk, by rintro _ ⟨X, rfl, hX⟩; exact outer_five_upper k hk hX⟩

end

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility
