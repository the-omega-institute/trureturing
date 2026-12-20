/- GID: D5/S3/Combinatorics/LymRankThree/CommonNeighbors
   generality: G
   mirror-B: D5/B/S3/Combinatorics/LymRankThree/CommonNeighbors
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: A common-neighbor lower bound on the number of ordered triangles in a finite graph. -/

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! A common-neighbor lower bound on the number of ordered triangles in a finite graph. -/

noncomputable section

namespace D5.S3.Combinatorics.LymRankThree

open Finset
open scoped BigOperators Classical
section Graph

variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- The number of ordered pairs of adjacent vertices. -/
def orderedEdgeCount : ℕ :=
  (univ.filter fun uv : V × V => G.Adj uv.1 uv.2).card

/-- The number of ordered triples of pairwise adjacent vertices. -/
def orderedTriangleCount : ℕ :=
  (univ.filter fun uvw : V × V × V =>
    G.Adj uvw.1 uvw.2.1 ∧ G.Adj uvw.1 uvw.2.2 ∧ G.Adj uvw.2.1 uvw.2.2).card

/-- The finite set of common neighbors of two vertices. -/
private def commonNeighborFinset (u v : V) : Finset V :=
  G.neighborFinset u ∩ G.neighborFinset v

private theorem card_filter_eq_sum_indicator {α : Type*} (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    ((s.filter P).card : ℝ) = ∑ x ∈ s, if P x then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter]
  simp

private theorem orderedEdgeCount_eq_sum_degree :
    (orderedEdgeCount G : ℝ) = ∑ u : V, (G.degree u : ℝ) := by
  rw [orderedEdgeCount, card_filter_eq_sum_indicator, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter,
    card_filter_eq_sum_indicator]

private theorem orderedTriangleCount_eq_sum_commonNeighbors :
    (orderedTriangleCount G : ℝ) =
      ∑ u : V, ∑ v ∈ G.neighborFinset u, ((commonNeighborFinset G u v).card : ℝ) := by
  rw [orderedTriangleCount, card_filter_eq_sum_indicator, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  rw [Fintype.sum_prod_type, G.neighborFinset_eq_filter, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  by_cases huv : G.Adj u v
  · have hfilter : commonNeighborFinset G u v =
        univ.filter (fun w => G.Adj u w ∧ G.Adj v w) := by
      ext w
      simp [commonNeighborFinset]
    rw [if_pos huv, hfilter, card_filter_eq_sum_indicator]
    simp [huv]
  · simp [huv]

private theorem degree_add_degree_sub_card_le_commonNeighbors (u v : V) :
    (G.degree u : ℝ) + (G.degree v : ℝ) - (Fintype.card V : ℝ) ≤
      ((commonNeighborFinset G u v).card : ℝ) := by
  have hUnion : ((G.neighborFinset u ∪ G.neighborFinset v).card : ℝ) ≤
      (Fintype.card V : ℝ) := by
    exact_mod_cast Finset.card_le_univ (G.neighborFinset u ∪ G.neighborFinset v)
  have hCard : ((G.neighborFinset u ∪ G.neighborFinset v).card : ℝ) +
      ((commonNeighborFinset G u v).card : ℝ) =
      (G.degree u : ℝ) + (G.degree v : ℝ) := by
    rw [commonNeighborFinset, ← G.card_neighborFinset_eq_degree u,
      ← G.card_neighborFinset_eq_degree v]
    exact_mod_cast Finset.card_union_add_card_inter (G.neighborFinset u) (G.neighborFinset v)
  linarith only [hUnion, hCard]

private theorem orderedTriangleCount_ge_degreeSquares :
    2 * (∑ u : V, (G.degree u : ℝ) ^ 2) -
      (Fintype.card V : ℝ) * (orderedEdgeCount G : ℝ) ≤ (orderedTriangleCount G : ℝ) := by
  let d (u : V) : ℝ := G.degree u
  let m : ℝ := Fintype.card V
  have hSwap :
      (∑ u : V, ∑ v ∈ G.neighborFinset u, d v) =
        ∑ u : V, ∑ _v ∈ G.neighborFinset u, d u := by
    simp_rw [G.neighborFinset_eq_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases huv : G.Adj u v
    · simp [huv, (G.adj_comm u v).mp huv]
    · have hvu : ¬ G.Adj v u := fun h => huv ((G.adj_comm u v).mpr h)
      simp [huv, hvu]
  have hDegree (u : V) : (∑ _v ∈ G.neighborFinset u, d u) = d u ^ 2 := by
    simp [d, nsmul_eq_mul, G.card_neighborFinset_eq_degree, pow_two]
  have hSize (u : V) : (∑ _v ∈ G.neighborFinset u, m) = m * d u := by
    simp [d, nsmul_eq_mul, G.card_neighborFinset_eq_degree, mul_comm]
  have hEdges : (∑ u : V, d u) = (orderedEdgeCount G : ℝ) :=
    (orderedEdgeCount_eq_sum_degree G).symm
  calc
    2 * (∑ u : V, d u ^ 2) - m * (orderedEdgeCount G : ℝ) =
        ∑ u : V, ∑ v ∈ G.neighborFinset u, (d u + d v - m) := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      rw [hSwap]
      simp only [hDegree, hSize, ← Finset.mul_sum, hEdges, two_mul]
    _ ≤ ∑ u : V, ∑ v ∈ G.neighborFinset u, ((commonNeighborFinset G u v).card : ℝ) := by
      exact Finset.sum_le_sum fun u _ =>
        Finset.sum_le_sum fun v _ => degree_add_degree_sub_card_le_commonNeighbors G u v
    _ = (orderedTriangleCount G : ℝ) := (orderedTriangleCount_eq_sum_commonNeighbors G).symm

/-- The ordered triangle bound, with all count arithmetic in the reals. -/
theorem orderedTriangleCount_lower_bound :
    2 * (orderedEdgeCount G : ℝ) ^ 2 -
      (Fintype.card V : ℝ) ^ 2 * (orderedEdgeCount G : ℝ) ≤
        (Fintype.card V : ℝ) * (orderedTriangleCount G : ℝ) := by
  let m : ℝ := Fintype.card V
  have hm : 0 ≤ m := Nat.cast_nonneg _
  have hCS : (orderedEdgeCount G : ℝ) ^ 2 ≤ m * ∑ u : V, (G.degree u : ℝ) ^ 2 := by
    rw [orderedEdgeCount_eq_sum_degree]
    simpa only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_univ, m] using
      (Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset V)
        (fun _ => (1 : ℝ)) (fun u => (G.degree u : ℝ)))
  calc
    2 * (orderedEdgeCount G : ℝ) ^ 2 - m ^ 2 * (orderedEdgeCount G : ℝ) ≤
        2 * (m * ∑ u : V, (G.degree u : ℝ) ^ 2) - m ^ 2 * (orderedEdgeCount G : ℝ) :=
      sub_le_sub_right (mul_le_mul_of_nonneg_left hCS (by norm_num)) _
    _ = m * (2 * (∑ u : V, (G.degree u : ℝ) ^ 2) - m * (orderedEdgeCount G : ℝ)) := by
      ring
    _ ≤ m * (orderedTriangleCount G : ℝ) :=
      mul_le_mul_of_nonneg_left (orderedTriangleCount_ge_degreeSquares G) hm

end Graph

end D5.S3.Combinatorics.LymRankThree
