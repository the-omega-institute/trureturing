/- GID: D5/S3/Combinatorics/Graph/Betweenness/MostafaSpearmanGraph
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/MostafaSpearmanGraph
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: none
   digest: Relates native degree classes to the unordered geodesic score. -/

import D5.S3.Combinatorics.Graph.Betweenness.UnicyclicScoreClasses
import Mathlib.Algebra.BigOperators.Sym

open SimpleGraph Finset
open MostafaGeometry MostafaUnicyclic
open D5.S3.Combinatorics.Graph.UnicyclicMinimization
open D5.S3.Combinatorics.Graph.ZeroForcing.Unicyclic
open scoped BigOperators Sym2

namespace MostafaSpearmanGraph

noncomputable section

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The source fraction summed once per unordered pair of distinct endpoints away from v. -/
def betweenness (v : V) : ℚ := by
  classical
  exact ∑ e ∈ ((univ : Finset V).erase v).sym2 with ¬ e.IsDiag,
    Sym2.lift ⟨pathFraction G v, pathFraction_swap (G := G) v⟩ e

theorem betweenness_eq_ordered [LinearOrder V] (v : V) :
    betweenness G v = MostafaGeometry.betweenness G v := by
  classical
  let fraction : Sym2 V → ℚ := Sym2.lift ⟨pathFraction G v, pathFraction_swap (G := G) v⟩
  let endpoints : Finset V := univ.erase v
  have hdom : (univ.erase v : Finset V) = @Finset.erase V (Classical.decEq V) univ v := by
    ext x
    simp
  have hsum := Finset.sum_sym2_filter_not_isDiag endpoints fraction
  unfold betweenness MostafaGeometry.betweenness MostafaGeometry.endpointPairs
  calc
    _ = ∑ e ∈ endpoints.sym2 with ¬ e.IsDiag, fraction e := by
      apply Finset.sum_congr
      · ext e
        simp only [mem_filter]
        rw [show endpoints = univ.erase v from rfl, hdom]
      · intro e _
        obtain ⟨a, b⟩ := e
        simp only [fraction, Sym2.lift_mk]
        exact congrArg (fun inst : DecidableEq V =>
          @pathFraction V _ inst G _ v a b) (Subsingleton.elim _ _)
    _ = _ := hsum.trans (Finset.sum_congr ?_ (fun _ _ => rfl))
  · ext p
    simp only [endpoints, mem_filter, mem_offDiag, mem_erase, mem_univ, and_true, true_and]
    exact ⟨fun ⟨⟨ha, hb, _⟩, hlt⟩ => ⟨hlt, ha, hb⟩,
      fun ⟨hlt, ha, hb⟩ => ⟨⟨ha, hb, hlt.ne⟩, hlt⟩⟩

private abbrev vertexOrder : LinearOrder V :=
  LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective

private theorem betweenness_nonneg (v : V) : 0 ≤ betweenness G v := by
  let := vertexOrder (V := V)
  rw [betweenness_eq_ordered]
  exact MostafaGeometry.betweenness_nonneg v

private theorem betweenness_zero_iff (hG : G.Connected) (v : V) :
    betweenness G v = 0 ↔ ∀ x y, G.Adj v x → G.Adj v y → x ≠ y → G.Adj x y := by
  let := vertexOrder (V := V)
  rw [betweenness_eq_ordered]
  exact betweenness_eq_zero_iff_neighbors_pairwise hG v

private theorem leaf_zero (hG : G.Connected) {v : V} (hv : G.degree v = 1) :
    betweenness G v = 0 := by
  let := vertexOrder (V := V)
  rw [betweenness_eq_ordered]
  exact betweenness_eq_zero_of_degree_one hG hv

theorem tree_zero_iff_leaf (hG : G.IsTree) (hn : 3 ≤ Fintype.card V) (v : V) :
    betweenness G v = 0 ↔ G.degree v = 1 := by
  classical
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  refine ⟨fun hz => ?_, leaf_zero G hG.connected⟩
  have hd := hG.connected.preconnected.degree_pos_of_nontrivial v
  by_contra h
  have hcard : 1 < (G.neighborFinset v).card := by
    change 1 < G.degree v
    omega
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  have hx' := (mem_neighborFinset _ _ _).mp hx
  have hy' := (mem_neighborFinset _ _ _).mp hy
  have he := (betweenness_zero_iff G hG.connected v).mp hz x y hx' hy' hxy
  exact hG.isAcyclic.cliqueFree_three {v, x, y} (is3Clique_triple_iff.mpr ⟨hx', hy', he⟩)

def zeroVertices : Finset V :=
  univ.filter (fun v => betweenness G v = 0)

@[simp] theorem mem_zeroVertices (v : V) :
    v ∈ zeroVertices G ↔ betweenness G v = 0 := by
  simp [zeroVertices]

/-- Handshake identity with the leaf deficit and the total hub excess kept in ℕ. -/
private theorem degree_balance (hd : ∀ v, 0 < G.degree v) :
    (leaves (fun v => G.degree v)).card + 2 * G.edgeFinset.card =
      2 * Fintype.card V + (hubs (fun v => G.degree v)).card + ∑ v ∈ hubs (fun v => G.degree v), (G.degree v - 3) := by
  classical
  have pointwise (v : V) :
      G.degree v + (if G.degree v = 1 then 1 else 0) =
        2 + (if 3 ≤ G.degree v then 1 else 0) + (if 3 ≤ G.degree v then G.degree v - 3 else 0) := by
    have := hd v
    split_ifs <;> omega
  have hsum := sum_congr (rfl : (univ : Finset V) = univ) (fun v _ => pointwise v)
  simp only [sum_add_distrib, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_one,
    card_univ, sum_degrees_eq_twice_card_edges] at hsum
  simpa only [leaves, hubs, Nat.mul_comm (Fintype.card V) 2, Nat.add_comm (2 * G.edgeFinset.card)]
    using hsum

private theorem exists_nonleaf (hG : G.Connected) (hn : 3 ≤ Fintype.card V) :
    ∃ v, 1 < G.degree v := by
  classical
  by_contra! hall
  have hsum : (∑ v, G.degree v) ≤ Fintype.card V := by
    simpa using (Finset.sum_le_sum (fun v (_ : v ∈ (univ : Finset V)) => hall v))
  rw [G.sum_degrees_eq_twice_card_edges] at hsum
  have h := hG.card_vert_le_card_edgeSet_add_one
  simp only [Nat.card_eq_fintype_card, ← edgeFinset_card] at h
  omega

/-- Graph hypotheses needed for the degree–betweenness midrank inequality. -/
structure GraphHypotheses : Prop where
  degree_pos : ∀ v, 0 < G.degree v
  scores : ScoreClasses (fun v => G.degree v) (betweenness G)
  leaf_count_pos : 0 < (leaves (fun v => G.degree v)).card
  hub_count_le_leaf_count : (hubs (fun v => G.degree v)).card ≤ (leaves (fun v => G.degree v)).card
  leaf_count_le_zero_count : (leaves (fun v => G.degree v)).card ≤ (zeroVertices G).card
  zero_count_lt_order : (zeroVertices G).card < Fintype.card V

/-- Graph-side statement at the two source classes and their original order thresholds. -/
private theorem graph_hypotheses (hG : G.Connected)
    (hclass : (G.IsTree ∧ 3 ≤ Fintype.card V) ∨
      (4 ≤ Fintype.card V ∧ G.edgeFinset.card = Fintype.card V ∧
        ∃ u v, G.degree u ≠ G.degree v)) : GraphHypotheses G := by
  classical
  have hn : 3 ≤ Fintype.card V := by rcases hclass with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hd (v : V) : 0 < G.degree v := hG.preconnected.degree_pos_of_nontrivial v
  have leafSubset : leaves (fun v => G.degree v) ⊆ zeroVertices G :=
    fun {_} hv => (mem_zeroVertices G _).mpr (leaf_zero G hG ((mem_leaves (fun v => G.degree v) _).mp hv))
  have hbalance := degree_balance G hd
  have countZeros (v : V) (hv : 0 < betweenness G v) :
      (zeroVertices G).card < Fintype.card V := by
    rw [← card_univ (α := V)]
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨subset_univ _, fun he => hv.ne' ((mem_zeroVertices G v).mp (he ▸ mem_univ v))⟩)
  refine ⟨hd, ⟨betweenness_nonneg G, fun _ => leaf_zero G hG, ?_⟩, ?_, ?_,
    card_le_card leafSubset, ?_⟩
  · intro v hv
    rcases hclass with ⟨hT, _⟩ | ⟨_, hm, _⟩
    · exact lt_of_le_of_ne (betweenness_nonneg G v) (fun he =>
        by have := (tree_zero_iff_leaf G hT hn v).mp he.symm; omega)
    · have hu : IsUnicyclic G := ⟨hG, by simpa [edgeFinset_card, Nat.card_eq_fintype_card] using hm⟩
      let := vertexOrder (V := V)
      rw [betweenness_eq_ordered]
      exact (native_scoreClasses hu).hub_positive v hv
  · rcases hclass with ⟨hT, _⟩ | ⟨_, hm, hnr⟩
    · have := hT.card_edgeFinset
      omega
    · have hu : IsUnicyclic G := ⟨hG, by simpa [edgeFinset_card, Nat.card_eq_fintype_card] using hm⟩
      obtain ⟨a, c, hc, huniq⟩ := exists_uniqueCycle_of_isUnicyclic hu
      let := vertexOrder (V := V)
      obtain ⟨v, _, hv⟩ := exists_cycle_hub_of_nonregular hG (c := c) ⟨hc, huniq⟩ hnr
      have := Finset.card_pos.mpr ⟨v, hv⟩
      omega
  · rcases hclass with ⟨hT, _⟩ | ⟨_, hm, _⟩
    · have := hT.card_edgeFinset
      omega
    · omega
  · rcases hclass with ⟨hT, _⟩ | ⟨_, hm, hnr⟩
    · obtain ⟨v, hv⟩ := exists_nonleaf G hG hn
      exact countZeros v (lt_of_le_of_ne (betweenness_nonneg G v) (fun he =>
        by have := (tree_zero_iff_leaf G hT hn v).mp he.symm; omega))
    · have hu : IsUnicyclic G := ⟨hG, by simpa [edgeFinset_card, Nat.card_eq_fintype_card] using hm⟩
      obtain ⟨a, c, hc, huniq⟩ := exists_uniqueCycle_of_isUnicyclic hu
      let := vertexOrder (V := V)
      obtain ⟨v, _, hv⟩ := exists_cycle_hub_of_nonregular hG (c := c) ⟨hc, huniq⟩ hnr
      apply countZeros v
      rw [betweenness_eq_ordered]
      exact (native_scoreClasses hu).hub_positive v ((mem_hubs (fun v => G.degree v) _).mp hv)

end

/-- Source-facing interface with degree and edge counts on an arbitrary finite vertex type. -/
theorem source_graph_hypotheses {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) :
    letI : DecidableRel G.Adj := Classical.decRel G.Adj
    (G.IsTree ∧ 3 ≤ Fintype.card V) ∨
      (4 ≤ Fintype.card V ∧ Nat.card G.edgeSet = Fintype.card V ∧
        ∃ u v, G.degree u ≠ G.degree v) →
      GraphHypotheses G := by
  let : DecidableRel G.Adj := Classical.decRel G.Adj
  intro hclass
  exact @graph_hypotheses V _ G (Classical.decRel G.Adj) hG (by
    simpa only [edgeFinset_card, Nat.card_eq_fintype_card] using hclass)

end MostafaSpearmanGraph
