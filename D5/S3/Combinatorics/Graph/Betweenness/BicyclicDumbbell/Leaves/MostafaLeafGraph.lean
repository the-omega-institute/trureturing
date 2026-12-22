/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leaves/MostafaLeafGraph
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Prove the strict bicyclic score bound at large orders with leaves. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leaves.MostafaLeafArithmetic
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leaves.MostafaLeafPairs
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

open SimpleGraph Finset MostafaUnicyclic
open scoped BigOperators Sym2

namespace MostafaLeaf

noncomputable section

section Rank

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- In a connected graph of cycle rank at most two, a vertex with three or
more neighbors has two nonadjacent neighbors. -/
theorem no_simplicial_hub (hG : G.Connected)
    (hm : G.edgeFinset.card ≤ Fintype.card V + 1) {v : V}
    (hv : 3 ≤ G.degree v) :
    ¬ (∀ x y, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y) := by
  classical
  intro hclique
  let S := G.neighborSet v
  let E := G.edgeFinset ∩ S.toFinset.sym2
  let R := G.deleteEdges (E : Set (Sym2 V))
  have hmem (x y : V) :
      s(x, y) ∈ E ↔ G.Adj x y ∧ G.Adj v x ∧ G.Adj v y := by
    simp [E, S]
  have hstep {x y : V} (hxy : G.Adj x y) : R.Reachable x y := by
    by_cases he : s(x, y) ∈ E
    · obtain ⟨_, hx, hy⟩ := (hmem x y).mp he
      have hxv : R.Adj x v := deleteEdges_adj.mpr
        ⟨hx.symm, fun h => G.irrefl ((hmem x v).mp h).2.2⟩
      have hvy : R.Adj v y := deleteEdges_adj.mpr
        ⟨hy, fun h => G.irrefl ((hmem v y).mp h).2.1⟩
      exact hxv.reachable.trans hvy.reachable
    · exact (deleteEdges_adj.mpr ⟨hxy, he⟩ : R.Adj x y).reachable
  have hR : R.Connected := by
    let : Nonempty V := hG.nonempty
    refine ⟨fun x y => (hG.preconnected x y).elim fun w => ?_⟩
    induction w with
    | nil => exact Reachable.rfl
    | cons e _ ih => exact (hstep e).trans ih
  have heq : G.induce S = ⊤ :=
    induce_eq_top.mpr fun _ hx _ hy hne => hclique _ _ hx hy hne
  have hcardS : Fintype.card S = G.degree v := by
    simp [S, ← card_neighborFinset_eq_degree, neighborFinset]
  have hcardE : 3 ≤ E.card := by
    have hmap : E.card = (G.induce S).edgeFinset.card := by
      dsimp only [E]
      rw [← map_edgeFinset_induce, Finset.card_map]
    have hcount : Nat.card (G.induce S).edgeSet = (G.degree v).choose 2 := by
      rw [heq, Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_top_eq_card_choose_two, hcardS]
    rw [hmap, ← card_edgeSet, ← Nat.card_eq_fintype_card, hcount]
    exact (show 3 = (3 : ℕ).choose 2 by decide) ▸ Nat.choose_le_choose 2 hv
  have hsub : E ⊆ G.edgeFinset := Finset.inter_subset_left
  have hRcard : R.edgeFinset.card + E.card = G.edgeFinset.card := by
    dsimp only [R]
    rw [edgeFinset_deleteEdges, Finset.card_sdiff_of_subset hsub]
    exact Nat.sub_add_cancel (Finset.card_le_card hsub)
  have hmin := hR.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_edgeSet] at hmin
  omega

end Rank

section Counts

variable {V : Type*} [Fintype V]

/-- The degree-one, hub, positive degree-two and zero degree-two classes
partition a finite set with positive degrees and nonnegative scores. -/
private theorem count_partition (d : V → ℕ) (b : V → ℚ)
    (hd : ∀ v, 0 < d v) (hb : ∀ v, 0 ≤ b v) :
    Fintype.card V =
      (leaves d).card + (hubs d).card + (positiveTwos d b).card + (zeroTwos d b).card := by
  classical
  have pointwise (v : V) :
      1 = (if d v = 1 then 1 else 0) + (if 3 ≤ d v then 1 else 0) +
        (if d v = 2 ∧ 0 < b v then 1 else 0) + (if d v = 2 ∧ b v = 0 then 1 else 0) := by
    have hv := hd v
    by_cases hleaf : d v = 1
    · simp [hleaf]
    by_cases hhub : 3 ≤ d v
    · have htwo : d v ≠ 2 := by omega
      simp [hleaf, hhub, htwo]
    have htwo : d v = 2 := by omega
    rcases (hb v).eq_or_lt with hzero | hpos
    · simp [htwo, ← hzero]
    · simp [htwo, hpos, hpos.ne']
  have hsum := sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => pointwise v)
  simpa only [leaves, hubs, positiveTwos, zeroTwos, sum_add_distrib, ← sum_filter,
    sum_const, Nat.nsmul_eq_mul, mul_one, card_univ] using hsum

variable (G : SimpleGraph V) [DecidableRel G.Adj]

theorem degree_pos_of_bicyclic (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1) (v : V) : 0 < G.degree v := by
  classical
  have hone : 1 < Fintype.card V := by
    by_contra! h
    have hmax := G.card_edgeFinset_le_card_choose_two
    have hzero : (Fintype.card V).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
    omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp hone
  exact hG.preconnected.degree_pos_of_nontrivial v

private theorem hub_counts (hd : ∀ v, 0 < G.degree v)
    (hm : G.edgeFinset.card = Fintype.card V + 1) :
    1 ≤ (hubs fun v => G.degree v).card ∧
      (hubs fun v => G.degree v).card ≤ (leaves fun v => G.degree v).card + 2 := by
  classical
  have hsome : ∃ v, 3 ≤ G.degree v := by
    by_contra! h
    have hsum : (∑ v, G.degree v) ≤ 2 * Fintype.card V := by
      have hle := sum_le_sum (s := (univ : Finset V))
        (fun v _ => show G.degree v ≤ 2 from by have := h v; omega)
      simpa [Nat.mul_comm] using hle
    rw [G.sum_degrees_eq_twice_card_edges, hm] at hsum
    omega
  obtain ⟨v, hv⟩ := hsome
  refine ⟨card_pos.mpr ⟨v, (mem_hubs _ _).mpr hv⟩, ?_⟩
  have hlocal (v : V) :
      2 + (if 3 ≤ G.degree v then 1 else 0) ≤
        G.degree v + (if G.degree v = 1 then 1 else 0) := by
    have := hd v
    split_ifs <;> omega
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun v _ => hlocal v)
  simp only [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one,
    card_univ, G.sum_degrees_eq_twice_card_edges, hm] at hsum
  simp only [hubs, leaves]
  omega

variable [LinearOrder V]

/-- Leaves have score zero and hubs have positive score in a connected graph
of cycle rank at most two. -/
theorem score_classes (hG : G.Connected)
    (hm : G.edgeFinset.card ≤ Fintype.card V + 1) :
    ScoreClasses (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G) := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    rw [MostafaSpearmanGraph.betweenness_eq_ordered]
    exact MostafaGeometry.betweenness_nonneg v
  · intro v hv
    rw [MostafaSpearmanGraph.betweenness_eq_ordered]
    exact MostafaGeometry.betweenness_eq_zero_of_degree_one hG hv
  · intro v hv
    rw [MostafaSpearmanGraph.betweenness_eq_ordered]
    refine lt_of_le_of_ne (MostafaGeometry.betweenness_nonneg v) (fun hzero => ?_)
    exact no_simplicial_hub G hG hm hv
      ((MostafaGeometry.betweenness_eq_zero_iff_neighbors_pairwise hG v).mp hzero.symm)

/-- The native degree and betweenness counts satisfy the leaf-reduction bounds. -/
theorem bicyclic_count_bounds (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1) :
    let d := fun v => G.degree v
    let b := MostafaSpearmanGraph.betweenness G
    let L := (leaves d).card
    let H := (hubs d).card
    let P := (positiveTwos d b).card
    let Z := (zeroTwos d b).card
    1 ≤ H ∧ H ≤ L + 2 ∧ Fintype.card V = L + H + P + Z ∧
      L * P + (L + Z) * H ≤ MostafaPerfectReversal.concordant d b ∧
      MostafaPerfectReversal.discordant d b ≤ P * H + H * (H - 1) / 2 := by
  classical
  have hd := degree_pos_of_bicyclic G hG hm
  obtain ⟨hH, hHL⟩ := hub_counts G hd hm
  have hs := score_classes G hG hm.le
  exact ⟨hH, hHL, count_partition _ _ hd hs.nonnegative,
    concordant_lower_bound _ _ hs, discordant_upper_bound _ _ hd hs⟩

/-- Every connected rank-two simple graph with a leaf is strictly above the
triangle dumbbell bound at orders seventeen and higher. -/
theorem strict_bicyclic_with_leaf (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 17 ≤ Fintype.card V) (hleaf : ∃ v, G.degree v = 1) :
    4 * MostafaPerfectReversal.discordant (fun v => G.degree v)
        (MostafaSpearmanGraph.betweenness G) <
      (Fintype.card V - 6) * MostafaPerfectReversal.concordant (fun v => G.degree v)
        (MostafaSpearmanGraph.betweenness G) := by
  obtain ⟨v, hv⟩ := hleaf
  have hL : 1 ≤ (leaves fun v => G.degree v).card :=
    card_pos.mpr ⟨v, (mem_leaves _ _).mpr hv⟩
  have hbounds := bicyclic_count_bounds G hG hm
  dsimp only at hbounds
  obtain ⟨hH, hHL, hsum, hC, hD⟩ := hbounds
  exact strict_of_count_bounds hn hL hH hHL hsum hC hD

end Counts

end
end MostafaLeaf
