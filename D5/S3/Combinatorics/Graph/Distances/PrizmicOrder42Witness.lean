/- GID: D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42.diam_le_six_of_isWienerMinimizer; premises=D5/S3/Combinatorics/Graph/Distances/PrizmicOrder42Witness.witness_wiener
   digest: Exact cubic order-42 witness with certified shortest-path distances and Wiener index. -/

import D5.S3.Combinatorics.Graph.Distances.PrizmicOrder42Bound
import D5.S3.Combinatorics.Graph.Distances.GraphDistance

/-! The explicit order-42 witness and the shortest-path certificate for its Wiener index. -/

open Finset SimpleGraph
open scoped BigOperators
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.PrizmicOrder42

private def vertices : List Vertex := List.finRange 42

private def neighborTable : Array (List Vertex) := #[
  [16, 31, 33], [3, 7, 11], [4, 16, 30], [1, 25, 40], [2, 18, 22],
  [17, 36, 41], [9, 19, 31], [1, 13, 29], [21, 23, 33], [6, 10, 36],
  [9, 18, 28], [1, 19, 34], [14, 27, 39], [7, 32, 33], [12, 26, 30],
  [24, 40, 41], [0, 2, 40], [5, 34, 38], [4, 10, 20], [6, 11, 37],
  [18, 24, 32], [8, 39, 41], [4, 34, 39], [8, 26, 28], [15, 20, 37],
  [3, 27, 28], [14, 23, 37], [12, 25, 35], [10, 23, 25], [7, 30, 36],
  [2, 14, 29], [0, 6, 38], [13, 20, 35], [0, 8, 13], [11, 17, 22],
  [27, 32, 38], [5, 9, 29], [19, 24, 26], [17, 31, 35], [12, 21, 22],
  [3, 15, 16], [5, 15, 21]
]

private def neighbors (u : Vertex) : List Vertex := neighborTable.getD u.val []

/-- Row `v` stores the certified distances to target `v`. -/
private def distanceTable : Array (Array ℕ) := #[
  #[0, 4, 2, 3, 3, 4, 2, 3, 2, 3, 4, 4, 5, 2, 4, 3, 1, 3, 4, 3, 4, 3, 4, 3, 4, 4, 4, 4, 4, 4, 3, 1, 3, 1, 4, 3, 4, 4, 2, 4, 2, 4],
  #[4, 0, 4, 1, 4, 4, 3, 1, 4, 4, 4, 1, 4, 2, 4, 3, 3, 3, 5, 2, 4, 5, 3, 4, 4, 2, 4, 3, 3, 2, 3, 4, 3, 3, 2, 4, 3, 3, 4, 4, 2, 4],
  #[2, 4, 0, 3, 1, 4, 4, 3, 4, 4, 3, 4, 3, 4, 2, 3, 1, 4, 2, 5, 3, 4, 2, 4, 4, 4, 3, 4, 4, 2, 1, 3, 4, 3, 3, 5, 3, 4, 4, 3, 2, 4],
  #[3, 1, 3, 0, 4, 4, 4, 2, 4, 4, 3, 2, 3, 3, 4, 2, 2, 4, 4, 3, 4, 4, 4, 3, 3, 1, 4, 2, 2, 3, 4, 4, 4, 4, 3, 3, 4, 4, 4, 4, 1, 3],
  #[3, 4, 1, 4, 0, 4, 4, 4, 4, 3, 2, 3, 3, 4, 3, 4, 2, 3, 1, 4, 2, 3, 1, 4, 3, 4, 4, 4, 3, 3, 2, 4, 3, 4, 2, 4, 4, 4, 4, 2, 3, 4],
  #[4, 4, 4, 4, 4, 0, 3, 3, 3, 2, 3, 3, 4, 4, 4, 2, 4, 1, 4, 4, 4, 2, 3, 4, 3, 5, 5, 4, 4, 2, 3, 3, 4, 4, 2, 3, 1, 4, 2, 3, 3, 1],
  #[2, 3, 4, 4, 4, 3, 0, 4, 4, 1, 2, 2, 5, 4, 4, 4, 3, 3, 3, 1, 4, 5, 4, 4, 3, 4, 3, 4, 3, 3, 4, 1, 4, 3, 3, 3, 2, 2, 2, 5, 4, 4],
  #[3, 1, 3, 2, 4, 3, 4, 0, 3, 3, 4, 2, 4, 1, 3, 4, 4, 4, 4, 3, 3, 4, 4, 4, 4, 3, 4, 4, 4, 1, 2, 4, 2, 2, 3, 3, 2, 4, 4, 5, 3, 4],
  #[2, 4, 4, 4, 4, 3, 4, 3, 0, 4, 3, 5, 3, 2, 3, 3, 3, 4, 4, 4, 4, 1, 3, 1, 4, 3, 2, 4, 2, 4, 4, 3, 3, 1, 4, 4, 4, 3, 4, 2, 4, 2],
  #[3, 4, 4, 4, 3, 2, 1, 3, 4, 0, 1, 3, 5, 4, 4, 4, 4, 3, 2, 2, 3, 4, 4, 3, 4, 3, 4, 4, 2, 2, 3, 2, 4, 4, 4, 4, 1, 3, 3, 5, 5, 3],
  #[4, 4, 3, 3, 2, 3, 2, 4, 3, 1, 0, 4, 4, 4, 4, 4, 4, 4, 1, 3, 2, 4, 3, 2, 3, 2, 3, 3, 1, 3, 4, 3, 3, 4, 4, 4, 2, 4, 4, 4, 4, 4],
  #[4, 1, 4, 2, 3, 3, 2, 2, 5, 3, 4, 0, 4, 3, 4, 4, 4, 2, 4, 1, 4, 4, 2, 4, 3, 3, 3, 4, 4, 3, 4, 3, 4, 4, 1, 4, 4, 2, 3, 3, 3, 4],
  #[5, 4, 3, 3, 3, 4, 5, 4, 3, 5, 4, 4, 0, 4, 1, 4, 4, 4, 4, 4, 4, 2, 2, 3, 4, 2, 2, 1, 3, 3, 2, 4, 3, 4, 3, 2, 4, 3, 3, 1, 4, 3],
  #[2, 2, 4, 3, 4, 4, 4, 1, 2, 4, 4, 3, 4, 0, 4, 4, 3, 4, 3, 4, 2, 3, 5, 3, 3, 4, 4, 3, 4, 2, 3, 3, 1, 1, 4, 2, 3, 4, 3, 4, 4, 4],
  #[4, 4, 2, 4, 3, 4, 4, 3, 3, 4, 4, 4, 1, 4, 0, 4, 3, 5, 4, 3, 4, 3, 3, 2, 3, 3, 1, 2, 3, 2, 1, 5, 4, 4, 4, 3, 3, 2, 4, 2, 4, 4],
  #[3, 3, 3, 2, 4, 2, 4, 4, 3, 4, 4, 4, 4, 4, 4, 0, 2, 3, 3, 3, 2, 2, 4, 4, 1, 3, 3, 4, 4, 4, 4, 4, 3, 4, 4, 4, 3, 2, 4, 3, 1, 1],
  #[1, 3, 1, 2, 2, 4, 3, 4, 3, 4, 4, 4, 4, 3, 3, 2, 0, 4, 3, 4, 4, 4, 3, 4, 3, 3, 4, 4, 4, 3, 2, 2, 4, 2, 4, 4, 4, 4, 3, 4, 1, 3],
  #[3, 3, 4, 4, 3, 1, 3, 4, 4, 3, 4, 2, 4, 4, 5, 3, 4, 0, 4, 3, 4, 3, 2, 5, 4, 4, 5, 3, 5, 3, 4, 2, 3, 4, 1, 2, 2, 4, 1, 3, 4, 2],
  #[4, 5, 2, 4, 1, 4, 3, 4, 4, 2, 1, 4, 4, 3, 4, 3, 3, 4, 0, 4, 1, 4, 2, 3, 2, 3, 4, 4, 2, 4, 3, 4, 2, 4, 3, 3, 3, 3, 4, 3, 4, 4],
  #[3, 2, 5, 3, 4, 4, 1, 3, 4, 2, 3, 1, 4, 4, 3, 3, 4, 3, 4, 0, 3, 5, 3, 3, 2, 4, 2, 5, 4, 4, 4, 2, 4, 4, 2, 4, 3, 1, 3, 4, 4, 4],
  #[4, 4, 3, 4, 2, 4, 4, 3, 4, 3, 2, 4, 4, 2, 4, 2, 4, 4, 1, 3, 0, 4, 3, 4, 1, 4, 3, 3, 3, 4, 4, 4, 1, 3, 4, 2, 4, 2, 3, 4, 3, 3],
  #[3, 5, 4, 4, 3, 2, 5, 4, 1, 4, 4, 4, 2, 3, 3, 2, 4, 3, 4, 5, 4, 0, 2, 2, 3, 4, 3, 3, 3, 4, 4, 4, 4, 2, 3, 4, 3, 4, 4, 1, 3, 1],
  #[4, 3, 2, 4, 1, 3, 4, 4, 3, 4, 3, 2, 2, 5, 3, 4, 3, 2, 2, 3, 3, 2, 0, 4, 4, 4, 4, 3, 4, 4, 3, 4, 4, 4, 1, 4, 4, 4, 3, 1, 4, 3],
  #[3, 4, 4, 3, 4, 4, 4, 4, 1, 3, 2, 4, 3, 3, 2, 4, 4, 5, 3, 3, 4, 2, 4, 0, 3, 2, 1, 3, 1, 4, 3, 4, 4, 2, 5, 4, 4, 2, 5, 3, 4, 3],
  #[4, 4, 4, 3, 3, 3, 3, 4, 4, 4, 3, 3, 4, 3, 3, 1, 3, 4, 2, 2, 1, 3, 4, 3, 0, 4, 2, 4, 4, 5, 4, 4, 2, 4, 4, 3, 4, 1, 4, 4, 2, 2],
  #[4, 2, 4, 1, 4, 5, 4, 3, 3, 3, 2, 3, 2, 4, 3, 3, 3, 4, 3, 4, 4, 4, 4, 2, 4, 0, 3, 1, 1, 4, 4, 4, 3, 4, 4, 2, 4, 4, 3, 3, 2, 4],
  #[4, 4, 3, 4, 4, 5, 3, 4, 2, 4, 3, 3, 2, 4, 1, 3, 4, 5, 4, 2, 3, 3, 4, 1, 2, 3, 0, 3, 2, 3, 2, 4, 4, 3, 4, 4, 4, 1, 5, 3, 4, 4],
  #[4, 3, 4, 2, 4, 4, 4, 4, 4, 4, 3, 4, 1, 3, 2, 4, 4, 3, 4, 5, 3, 3, 3, 3, 4, 1, 3, 0, 2, 4, 3, 3, 2, 4, 4, 1, 5, 4, 2, 2, 3, 4],
  #[4, 3, 4, 2, 3, 4, 3, 4, 2, 2, 1, 4, 3, 4, 3, 4, 4, 5, 2, 4, 3, 3, 4, 1, 4, 1, 2, 2, 0, 4, 4, 4, 4, 3, 5, 3, 3, 3, 4, 4, 3, 4],
  #[4, 2, 2, 3, 3, 2, 3, 1, 4, 2, 3, 3, 3, 2, 2, 4, 3, 3, 4, 4, 4, 4, 4, 4, 5, 4, 3, 4, 4, 0, 1, 4, 3, 3, 4, 4, 1, 4, 4, 4, 4, 3],
  #[3, 3, 1, 4, 2, 3, 4, 2, 4, 3, 4, 4, 2, 3, 1, 4, 2, 4, 3, 4, 4, 4, 3, 3, 4, 4, 2, 3, 4, 1, 0, 4, 4, 4, 4, 4, 2, 3, 5, 3, 3, 4],
  #[1, 4, 3, 4, 4, 3, 1, 4, 3, 2, 3, 3, 4, 3, 5, 4, 2, 2, 4, 2, 4, 4, 4, 4, 4, 4, 4, 3, 4, 4, 4, 0, 3, 2, 3, 2, 3, 3, 1, 5, 3, 4],
  #[3, 3, 4, 4, 3, 4, 4, 2, 3, 4, 3, 4, 3, 1, 4, 3, 4, 3, 2, 4, 1, 4, 4, 4, 2, 3, 4, 2, 4, 3, 4, 3, 0, 2, 4, 1, 4, 3, 2, 4, 4, 4],
  #[1, 3, 3, 4, 4, 4, 3, 2, 1, 4, 4, 4, 4, 1, 4, 4, 2, 4, 4, 4, 3, 2, 4, 2, 4, 4, 3, 4, 3, 3, 4, 2, 2, 0, 5, 3, 4, 4, 3, 3, 3, 3],
  #[4, 2, 3, 3, 2, 2, 3, 3, 4, 4, 4, 1, 3, 4, 4, 4, 4, 1, 3, 2, 4, 3, 1, 5, 4, 4, 4, 4, 5, 4, 4, 3, 4, 5, 0, 3, 3, 3, 2, 2, 4, 3],
  #[3, 4, 5, 3, 4, 3, 3, 3, 4, 4, 4, 4, 2, 2, 3, 4, 4, 2, 3, 4, 2, 4, 4, 4, 3, 2, 4, 1, 3, 4, 4, 2, 1, 3, 3, 0, 4, 4, 1, 3, 4, 4],
  #[4, 3, 3, 4, 4, 1, 2, 2, 4, 1, 2, 4, 4, 3, 3, 3, 4, 2, 3, 3, 4, 3, 4, 4, 4, 4, 4, 5, 3, 1, 2, 3, 4, 4, 3, 4, 0, 4, 3, 4, 4, 2],
  #[4, 3, 4, 4, 4, 4, 2, 4, 3, 3, 4, 2, 3, 4, 2, 2, 4, 4, 3, 1, 2, 4, 4, 2, 1, 4, 1, 4, 3, 4, 3, 3, 3, 4, 3, 4, 4, 0, 4, 4, 3, 3],
  #[2, 4, 4, 4, 4, 2, 2, 4, 4, 3, 4, 3, 3, 3, 4, 4, 3, 1, 4, 3, 3, 4, 3, 5, 4, 3, 5, 2, 4, 4, 5, 1, 2, 3, 2, 1, 3, 4, 0, 4, 4, 3],
  #[4, 4, 3, 4, 2, 3, 5, 5, 2, 5, 4, 3, 1, 4, 2, 3, 4, 3, 3, 4, 4, 1, 1, 3, 4, 3, 3, 2, 4, 4, 3, 5, 4, 3, 2, 3, 4, 4, 4, 0, 4, 2],
  #[2, 2, 2, 1, 3, 3, 4, 3, 4, 5, 4, 3, 4, 4, 4, 1, 1, 4, 4, 4, 3, 3, 4, 4, 2, 2, 4, 3, 3, 4, 3, 3, 4, 3, 4, 4, 4, 3, 4, 4, 0, 2],
  #[4, 4, 4, 3, 4, 1, 4, 4, 2, 3, 4, 4, 3, 4, 4, 1, 3, 2, 4, 4, 3, 1, 3, 3, 2, 4, 4, 4, 4, 3, 4, 4, 4, 3, 3, 4, 2, 3, 3, 2, 2, 0]
]

private def label (u v : Vertex) : ℕ :=
  (distanceTable.getD v.val #[]).getD u.val 0

private theorem forall_vertices {p : Vertex → Bool} (h : vertices.all p = true) :
    ∀ u : Vertex, p u = true :=
  fun u => List.all_eq_true.mp h u (List.mem_finRange u)

private def graphCheck (u : Vertex) : Bool :=
  decide (u ∉ neighbors u) &&
  decide ((neighbors u).Nodup) &&
  decide ((neighbors u).length = 3) &&
  (neighbors u).all (fun v => decide (u ∈ neighbors v))

set_option maxRecDepth 8192 in
private theorem graphCheck_ok : vertices.all graphCheck = true := by decide +kernel

private theorem graphCheck_spec (u : Vertex) :
    u ∉ neighbors u ∧ (neighbors u).Nodup ∧ (neighbors u).length = 3 ∧
      ∀ v ∈ neighbors u, u ∈ neighbors v := by
  simpa [graphCheck, and_assoc] using forall_vertices graphCheck_ok u

/-- The graph with the adjacency lists decoded from this graph6 string:

`iAG?A???_?g????O??O??g??C??OO?CG???A?G??O???C????CGC?????C?_?C?A?A?@O@???@?@??KC?????@?_?_GO????GGO?????AC@C??@????Og????_?G_?C?o??C?E????C?OO???` -/
def witness : SimpleGraph Vertex where
  Adj u v := v ∈ neighbors u
  symm := ⟨fun {u v} h => (graphCheck_spec u).2.2.2 v h⟩
  loopless := ⟨fun u => (graphCheck_spec u).1⟩

open scoped Classical in
private theorem witness_cubic : witness.IsRegularOfDegree 3 := by
  classical
  intro u
  have h : witness.neighborFinset u = (neighbors u).toFinset := by
    ext v
    rw [witness.mem_neighborFinset, List.mem_toFinset]
    rfl
  rw [← witness.card_neighborFinset_eq_degree, h,
    List.toFinset_card_of_nodup (graphCheck_spec u).2.1, (graphCheck_spec u).2.2.1]

private def entryCheck (u v : Vertex) : Bool :=
  decide (label u v = 0 ↔ u = v) &&
  decide (label u v ≤ 5) &&
  (neighbors u).all (fun w => decide (label u v ≤ label w v + 1)) &&
  (decide (label u v = 0) ||
    (neighbors u).any (fun w => decide (label w v + 1 = label u v)))

private def rowCheck (v : Vertex) : Bool :=
  vertices.all fun u => entryCheck u v

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
private theorem rowCheck_ok (v : Vertex) : rowCheck v = true := by
  fin_cases v <;> decide +kernel

private theorem entryCheck_spec (u v : Vertex) :
    (label u v = 0 ↔ u = v) ∧ label u v ≤ 5 ∧
    (∀ w ∈ neighbors u, label u v ≤ label w v + 1) ∧
    (label u v = 0 ∨ ∃ w ∈ neighbors u, label w v + 1 = label u v) := by
  simpa [entryCheck, and_assoc] using forall_vertices (rowCheck_ok v) u

private theorem witness_distances :
    witness.Connected ∧ ∀ u v, witness.dist u v = label u v := by
  apply OmegaMath.Combinatorics.Graph.GraphDistance.distance_certificate witness label
  · exact fun u v => (entryCheck_spec u v).1
  · intro u w v h
    exact (entryCheck_spec u v).2.2.1 w h
  · intro u v h
    exact (entryCheck_spec u v).2.2.2.resolve_left h

/-- The witness is a connected simple cubic graph on forty-two vertices. -/
theorem witness_in_class : InClass witness := ⟨witness_distances.1, witness_cubic⟩

/-- The largest actual shortest-path distance in the witness is five. -/
theorem witness_diam : witness.diam = 5 := by
  apply le_antisymm
  · obtain ⟨u, v, h⟩ := witness.exists_dist_eq_diam
    rw [← h, witness_distances.2]
    exact (entryCheck_spec u v).2.1
  · have h := witness.dist_le_diam (witness.connected_iff_ediam_ne_top.mp witness_distances.1)
      (u := 8) (v := 11)
    rw [witness_distances.2] at h
    have hlabel : label 8 11 = 5 := by decide +kernel
    simpa [hlabel] using h

private theorem sum_vertices (f : Vertex → ℕ) :
    ((vertices.map f).sum) = ∑ u : Vertex, f u := by
  simp only [vertices, ← List.sum_toFinset f (List.nodup_finRange 42), List.toFinset_finRange]

private def expectedRowTotal (v : Vertex) : ℕ :=
  (#[0, 4, 6, 7, 12, 20, 20, 20, 28, 28, 29, 33, 47, 41, 48, 52, 47, 58, 59, 60, 65,
    73, 66, 77, 75, 82, 84, 90, 85, 93, 92, 104, 103, 104, 114, 112, 115, 117, 123,
    129, 130, 131] : Array ℕ).getD v.val 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem row_total (v : Vertex) :
    (vertices.map fun u => if u < v then label u v else 0).sum = expectedRowTotal v := by
  fin_cases v <;> decide +kernel

private theorem sum_row_totals : (vertices.map expectedRowTotal).sum = 2783 := by
  decide +kernel

/-- The unordered sum of actual shortest-path distances in the witness is 2783. -/
theorem witness_wiener : wiener witness = 2783 := by
  unfold wiener
  rw [Finset.sum_comm]
  simp_rw [witness_distances.2, ← sum_vertices, row_total]
  exact sum_row_totals

end D5.S3.Combinatorics.Graph.Distances.PrizmicOrder42
