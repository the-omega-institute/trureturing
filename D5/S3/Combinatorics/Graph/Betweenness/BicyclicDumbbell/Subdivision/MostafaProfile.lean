/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Subdivision/MostafaProfile
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Restrict the possible small-order subdivision profiles. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leaves.MostafaSmallGraph
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaSubdivisionCounts

open SimpleGraph Finset MostafaPerfectReversal MostafaUnicyclic
open scoped BigOperators

namespace MostafaLeaf
set_option linter.unusedSectionVars false

noncomputable section

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The excess budget is saturated in every remaining tuple. -/
theorem residual_profile {n L H K Z : ℕ} (hr : Residual n L H K Z) :
    H + K = L + 2 ∧ L + H ≤ 6 ∧ n ≤ 15 := by
  unfold Residual at hr
  omega

/-- Saturation of the excess budget excludes degree five and above. -/
theorem saturated_degree_bound
    (hd : ∀ v, 0 < G.degree v)
    (hm : G.edgeFinset.card = Fintype.card V + 1)
    (heq : (hubs (fun v => G.degree v)).card +
      (exceptionalHubs (fun v => G.degree v)).card = (leaves (fun v => G.degree v)).card + 2) :
    ∀ v, G.degree v ≤ 4 := by
  classical
  let J := univ.filter fun v => 5 ≤ G.degree v
  have hlocal (v : V) :
      2 + (if 3 ≤ G.degree v then 1 else 0) + (if 4 ≤ G.degree v then 1 else 0) +
          (if 5 ≤ G.degree v then 1 else 0) ≤
        G.degree v + (if G.degree v = 1 then 1 else 0) := by
    have := hd v
    split_ifs <;> omega
  have hsum := sum_le_sum (s := (univ : Finset V)) (fun v _ => hlocal v)
  simp only [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one,
    card_univ, G.sum_degrees_eq_twice_card_edges, hm] at hsum
  simp only [hubs, exceptionalHubs, leaves] at heq
  have hj : J.card = 0 := by
    dsimp only [J]
    omega
  intro v
  by_contra! h
  have hv : v ∈ J := by simp [J, show 5 ≤ G.degree v by omega]
  have hp := card_pos.mpr ⟨v,hv⟩
  omega

theorem core_card (hd : ∀ v, 0 < G.degree v) :
    (univ.filter (fun v => G.degree v ≠ 2)).card =
      (leaves (fun v => G.degree v)).card + (hubs (fun v => G.degree v)).card := by
  classical
  have he : (univ.filter (fun v => G.degree v ≠ 2)) =
      leaves (fun v => G.degree v) ∪ hubs (fun v => G.degree v) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_leaves, mem_hubs]
    have := hd v
    omega
  have hdis : Disjoint (leaves (fun v => G.degree v)) (hubs (fun v => G.degree v)) := by
    simp only [Finset.disjoint_left, mem_leaves, mem_hubs]
    intro v h1 h2
    omega
  rw [he, card_union_of_disjoint hdis]

/-- A failure requires one of the residual profiles and at most six core
vertices, all having degree 1, 3 or 4. -/
theorem small_failure_profile (hG : G.Connected)
    (hm : G.edgeFinset.card = Fintype.card V + 1)
    (hn : 10 ≤ Fintype.card V) (hn' : Fintype.card V ≤ 16)
    (hleaf : ∃ v, G.degree v = 1)
    (hbad : (Fintype.card V - 6) * concordant (fun v => G.degree v)
      (MostafaSpearmanGraph.betweenness G) ≤
      4 * discordant (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G)) :
    Residual (Fintype.card V) (leaves (fun v => G.degree v)).card
      (hubs (fun v => G.degree v)).card (exceptionalHubs (fun v => G.degree v)).card
      (zeroTwos (fun v => G.degree v) (MostafaSpearmanGraph.betweenness G)).card ∧
    (∀ v, 1 ≤ G.degree v ∧ G.degree v ≤ 4) ∧
    (univ.filter (fun v => G.degree v ≠ 2)).card ≤ 6 ∧ Fintype.card V ≤ 15 := by
  have hr := residual_of_bicyclic_failure G hG hm hn hn' hleaf hbad
  obtain ⟨heq,hc,hnmax⟩ := residual_profile hr
  have hd := degree_pos_of_bicyclic G hG hm
  have hb := saturated_degree_bound G hd hm heq
  refine ⟨hr, fun v => ⟨hd v,hb v⟩, ?_, hnmax⟩
  rw [core_card G hd]
  exact hc

end
end MostafaLeaf
