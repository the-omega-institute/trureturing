/- GID: D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40.diam_le_six_of_isWienerMinimizer; premises=D5/S3/Combinatorics/Graph/Distances/PrizmicOrder40Witness.witness_wiener
   digest: Exact cubic order-40 witness with certified shortest-path distances and Wiener index. -/

import D5.S3.Combinatorics.Graph.Distances.PrizmicOrder40Bound
import D5.S3.Combinatorics.Graph.Distances.GraphDistance

/-! The explicit order-40 witness and the shortest-path certificate for its Wiener index. -/

open Finset SimpleGraph
open scoped BigOperators
set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.PrizmicOrder40

private def vertices : List Vertex := List.finRange 40

/-- The 60 edges of the cubic graph, written in increasing orientation. -/
def witnessEdges : List (Vertex × Vertex) := [
  (0, 26), (0, 31), (0, 38), (1, 3), (1, 7), (1, 16), (2, 4), (2, 15), (2, 30), (3, 11),
  (3, 25), (4, 20), (4, 22), (5, 17), (5, 29), (5, 36), (6, 9), (6, 19), (6, 31), (7, 13),
  (7, 29), (8, 21), (8, 23), (8, 33), (9, 10), (9, 36), (10, 18), (10, 25), (11, 19), (11, 22),
  (12, 14), (12, 35), (12, 39), (13, 20), (13, 23), (14, 29), (14, 30), (15, 21), (15, 36), (16, 24),
  (16, 26), (17, 34), (17, 38), (18, 24), (18, 32), (19, 39), (20, 32), (21, 28), (22, 34), (23, 31),
  (24, 37), (25, 28), (26, 30), (27, 28), (27, 35), (27, 38), (32, 35), (33, 37), (33, 39), (34, 37)
]

private def neighborTable : Array (List Vertex) := #[
  [26, 31, 38], [3, 7, 16], [4, 15, 30], [1, 11, 25], [2, 20, 22],
  [17, 29, 36], [9, 19, 31], [1, 13, 29], [21, 23, 33], [6, 10, 36],
  [9, 18, 25], [3, 19, 22], [14, 35, 39], [7, 20, 23], [12, 29, 30],
  [2, 21, 36], [1, 24, 26], [5, 34, 38], [10, 24, 32], [6, 11, 39],
  [4, 13, 32], [8, 15, 28], [4, 11, 34], [8, 13, 31], [16, 18, 37],
  [3, 10, 28], [0, 16, 30], [28, 35, 38], [21, 25, 27], [5, 7, 14],
  [2, 14, 26], [0, 6, 23], [18, 20, 35], [8, 37, 39], [17, 22, 37],
  [12, 27, 32], [5, 9, 15], [24, 33, 34], [0, 17, 27], [12, 19, 33]
]

private def neighbors (u : Vertex) : List Vertex := neighborTable.getD u.val []

/-- Row `v` stores the certified distances to target `v`. -/
private def distanceTable : Array (Array ℕ) := #[
  #[0, 3, 3, 4, 4, 3, 2, 4, 3, 3, 4, 4, 4, 3, 3, 4, 2, 2, 4, 3, 4, 4, 4, 2, 3, 4, 1, 2, 3, 4, 2, 1, 4, 4, 3, 3, 4, 4, 1, 4],
  #[3, 0, 4, 1, 4, 3, 4, 1, 4, 4, 3, 2, 4, 2, 3, 5, 1, 4, 3, 3, 3, 4, 3, 3, 2, 2, 2, 4, 3, 2, 3, 4, 4, 4, 4, 5, 4, 3, 4, 4],
  #[3, 4, 0, 4, 1, 3, 4, 4, 3, 3, 4, 3, 3, 3, 2, 1, 3, 4, 4, 4, 2, 2, 2, 4, 4, 4, 2, 4, 3, 3, 1, 4, 3, 4, 3, 4, 2, 4, 4, 4],
  #[4, 1, 4, 0, 3, 4, 3, 2, 4, 3, 2, 1, 4, 3, 4, 4, 2, 4, 3, 2, 4, 3, 2, 4, 3, 1, 3, 3, 2, 3, 4, 4, 4, 4, 3, 4, 4, 4, 4, 3],
  #[4, 4, 1, 3, 0, 4, 4, 3, 4, 4, 4, 2, 4, 2, 3, 2, 4, 3, 3, 3, 1, 3, 1, 3, 4, 4, 3, 4, 4, 4, 2, 4, 2, 4, 2, 3, 3, 3, 4, 4],
  #[3, 3, 3, 4, 4, 0, 3, 2, 4, 2, 3, 4, 3, 3, 2, 2, 4, 1, 4, 4, 4, 3, 3, 4, 4, 4, 4, 3, 4, 1, 3, 4, 5, 4, 2, 4, 1, 3, 2, 4],
  #[2, 4, 4, 3, 4, 3, 0, 4, 3, 1, 2, 2, 3, 3, 4, 3, 4, 4, 3, 1, 4, 4, 3, 2, 4, 3, 3, 4, 4, 4, 4, 1, 4, 3, 4, 4, 2, 4, 3, 2],
  #[4, 1, 4, 2, 3, 2, 4, 0, 3, 4, 4, 3, 3, 1, 2, 4, 2, 3, 4, 4, 2, 4, 4, 2, 3, 3, 3, 5, 4, 1, 3, 3, 3, 4, 4, 4, 3, 4, 4, 4],
  #[3, 4, 3, 4, 4, 4, 3, 3, 0, 4, 4, 4, 3, 2, 4, 2, 4, 4, 4, 3, 3, 1, 4, 1, 3, 3, 4, 3, 2, 4, 4, 2, 4, 1, 3, 4, 3, 2, 4, 2],
  #[3, 4, 3, 3, 4, 2, 1, 4, 4, 0, 1, 3, 4, 4, 4, 2, 4, 3, 2, 2, 4, 3, 4, 3, 3, 2, 4, 4, 3, 3, 4, 2, 3, 4, 4, 4, 1, 4, 4, 3],
  #[4, 3, 4, 2, 4, 3, 2, 4, 4, 1, 0, 3, 4, 4, 5, 3, 3, 4, 1, 3, 3, 3, 4, 4, 2, 1, 4, 3, 2, 4, 5, 3, 2, 4, 4, 3, 2, 3, 4, 4],
  #[4, 2, 3, 1, 2, 4, 2, 3, 4, 3, 3, 0, 3, 4, 4, 4, 3, 3, 4, 1, 3, 4, 1, 4, 4, 2, 4, 4, 3, 4, 4, 3, 4, 3, 2, 4, 4, 3, 4, 2],
  #[4, 4, 3, 4, 4, 3, 3, 3, 3, 4, 4, 3, 0, 4, 1, 4, 4, 4, 3, 2, 3, 4, 4, 4, 4, 4, 3, 2, 3, 2, 2, 4, 2, 2, 4, 1, 4, 3, 3, 1],
  #[3, 2, 3, 3, 2, 3, 3, 1, 2, 4, 4, 4, 4, 0, 3, 4, 3, 4, 3, 4, 1, 3, 3, 1, 4, 4, 4, 4, 4, 2, 4, 2, 2, 3, 4, 3, 4, 4, 4, 4],
  #[3, 3, 2, 4, 3, 2, 4, 2, 4, 4, 5, 4, 1, 3, 0, 3, 3, 3, 4, 3, 4, 4, 4, 4, 4, 5, 2, 3, 4, 1, 1, 4, 3, 3, 4, 2, 3, 4, 4, 2],
  #[4, 5, 1, 4, 2, 2, 3, 4, 2, 2, 3, 4, 4, 4, 3, 0, 4, 3, 4, 4, 3, 1, 3, 3, 5, 3, 3, 3, 2, 3, 2, 4, 4, 3, 4, 4, 1, 4, 4, 4],
  #[2, 1, 3, 2, 4, 4, 4, 2, 4, 4, 3, 3, 4, 3, 3, 4, 0, 4, 2, 4, 4, 5, 4, 4, 1, 3, 1, 4, 4, 3, 2, 3, 3, 3, 3, 4, 5, 2, 3, 4],
  #[2, 4, 4, 4, 3, 1, 4, 3, 4, 3, 4, 3, 4, 4, 3, 3, 4, 0, 4, 4, 4, 4, 2, 4, 3, 4, 3, 2, 3, 2, 4, 3, 4, 3, 1, 3, 2, 2, 1, 4],
  #[4, 3, 4, 3, 3, 4, 3, 4, 4, 2, 1, 4, 3, 3, 4, 4, 2, 4, 0, 4, 2, 4, 4, 4, 1, 2, 3, 3, 3, 5, 4, 4, 1, 3, 3, 2, 3, 2, 4, 4],
  #[3, 3, 4, 2, 3, 4, 1, 4, 3, 2, 3, 1, 2, 4, 3, 4, 4, 4, 4, 0, 4, 4, 2, 3, 4, 3, 4, 4, 4, 4, 4, 2, 4, 2, 3, 3, 3, 3, 4, 1],
  #[4, 3, 2, 4, 1, 4, 4, 2, 3, 4, 3, 3, 3, 1, 4, 3, 4, 4, 2, 4, 0, 4, 2, 2, 3, 4, 4, 3, 4, 3, 3, 3, 1, 4, 3, 2, 4, 4, 4, 4],
  #[4, 4, 2, 3, 3, 3, 4, 4, 1, 3, 3, 4, 4, 3, 4, 1, 5, 4, 4, 4, 4, 0, 4, 2, 4, 2, 4, 2, 1, 4, 3, 3, 4, 2, 4, 3, 2, 3, 3, 3],
  #[4, 3, 2, 2, 1, 3, 3, 4, 4, 4, 4, 1, 4, 3, 4, 3, 4, 2, 4, 2, 2, 4, 0, 4, 3, 3, 4, 4, 4, 4, 3, 4, 3, 3, 1, 4, 4, 2, 3, 3],
  #[2, 3, 4, 4, 3, 4, 2, 2, 1, 3, 4, 4, 4, 1, 4, 3, 4, 4, 4, 3, 2, 2, 4, 0, 4, 4, 3, 4, 3, 3, 4, 1, 3, 2, 4, 4, 4, 3, 3, 3],
  #[3, 2, 4, 3, 4, 4, 4, 3, 3, 3, 2, 4, 4, 4, 4, 5, 1, 3, 1, 4, 3, 4, 3, 4, 0, 3, 2, 4, 4, 4, 3, 4, 2, 2, 2, 3, 4, 1, 4, 3],
  #[4, 2, 4, 1, 4, 4, 3, 3, 3, 2, 1, 2, 4, 4, 5, 3, 3, 4, 2, 3, 4, 2, 3, 4, 3, 0, 4, 2, 1, 4, 5, 4, 3, 4, 4, 3, 3, 4, 3, 4],
  #[1, 2, 2, 3, 3, 4, 3, 3, 4, 4, 4, 4, 3, 4, 2, 3, 1, 3, 3, 4, 4, 4, 4, 3, 2, 4, 0, 3, 4, 3, 1, 2, 4, 4, 4, 4, 4, 3, 2, 4],
  #[2, 4, 4, 3, 4, 3, 4, 5, 3, 4, 3, 4, 2, 4, 3, 3, 4, 2, 3, 4, 3, 2, 4, 4, 4, 2, 3, 0, 1, 4, 4, 3, 2, 4, 3, 1, 4, 4, 1, 3],
  #[3, 3, 3, 2, 4, 4, 4, 4, 2, 3, 2, 3, 3, 4, 4, 2, 4, 3, 3, 4, 4, 1, 4, 3, 4, 1, 4, 1, 0, 5, 4, 4, 3, 3, 4, 2, 3, 4, 2, 4],
  #[4, 2, 3, 3, 4, 1, 4, 1, 4, 3, 4, 4, 2, 2, 1, 3, 3, 2, 5, 4, 3, 4, 4, 3, 4, 4, 3, 4, 5, 0, 2, 4, 4, 4, 3, 3, 2, 4, 3, 3],
  #[2, 3, 1, 4, 2, 3, 4, 3, 4, 4, 5, 4, 2, 4, 1, 2, 2, 4, 4, 4, 3, 3, 3, 4, 3, 5, 1, 4, 4, 2, 0, 3, 4, 4, 4, 3, 3, 4, 3, 3],
  #[1, 4, 4, 4, 4, 4, 1, 3, 2, 2, 3, 3, 4, 2, 4, 4, 3, 3, 4, 2, 3, 3, 4, 1, 4, 4, 2, 3, 4, 4, 3, 0, 4, 3, 4, 4, 3, 4, 2, 3],
  #[4, 4, 3, 4, 2, 5, 4, 3, 4, 3, 2, 4, 2, 2, 3, 4, 3, 4, 1, 4, 1, 4, 3, 3, 2, 3, 4, 2, 3, 4, 4, 4, 0, 4, 4, 1, 4, 3, 3, 3],
  #[4, 4, 4, 4, 4, 4, 3, 4, 1, 4, 4, 3, 2, 3, 3, 3, 3, 3, 3, 2, 4, 2, 3, 2, 2, 4, 4, 4, 3, 4, 4, 3, 4, 0, 2, 3, 4, 1, 4, 1],
  #[3, 4, 3, 3, 2, 2, 4, 4, 3, 4, 4, 2, 4, 4, 4, 4, 3, 1, 3, 3, 3, 4, 1, 4, 2, 4, 4, 3, 4, 3, 4, 4, 4, 2, 0, 4, 3, 1, 2, 3],
  #[3, 5, 4, 4, 3, 4, 4, 4, 4, 4, 3, 4, 1, 3, 2, 4, 4, 3, 2, 3, 2, 3, 4, 4, 3, 3, 4, 1, 2, 3, 3, 4, 1, 3, 4, 0, 5, 4, 2, 2],
  #[4, 4, 2, 4, 3, 1, 2, 3, 3, 1, 2, 4, 4, 4, 3, 1, 5, 2, 3, 3, 4, 2, 4, 4, 4, 3, 4, 4, 3, 2, 3, 3, 4, 4, 3, 5, 0, 4, 3, 4],
  #[4, 3, 4, 4, 3, 3, 4, 4, 2, 4, 3, 3, 3, 4, 4, 4, 2, 2, 2, 3, 4, 3, 2, 3, 1, 4, 3, 4, 4, 4, 4, 4, 3, 1, 1, 4, 4, 0, 3, 2],
  #[1, 4, 4, 4, 4, 2, 3, 4, 4, 4, 4, 4, 3, 4, 4, 4, 3, 1, 4, 4, 4, 3, 3, 3, 4, 3, 2, 1, 2, 3, 3, 2, 3, 4, 2, 2, 3, 3, 0, 4],
  #[4, 4, 4, 3, 4, 4, 2, 4, 2, 3, 4, 2, 1, 4, 2, 4, 4, 4, 4, 1, 4, 3, 3, 3, 3, 4, 4, 3, 4, 3, 3, 3, 3, 1, 3, 2, 4, 2, 4, 0]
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

/-- The simple graph with the supplied adjacency lists. -/
def witness : SimpleGraph Vertex where
  Adj u v := v ∈ neighbors u
  symm := ⟨fun {u v} h => (graphCheck_spec u).2.2.2 v h⟩
  loopless := ⟨fun u => (graphCheck_spec u).1⟩

set_option maxRecDepth 8192 in
private theorem witness_edge_list :
    vertices.flatMap (fun u => ((neighbors u).filter fun v => decide (u < v)).map (u, ·)) =
      witnessEdges := by decide +kernel

private theorem mem_witnessEdges_iff (u v : Vertex) :
    (u, v) ∈ witnessEdges ↔ witness.Adj u v ∧ u < v := by
  rw [← witness_edge_list]
  constructor
  · intro h
    obtain ⟨x, _, hx⟩ := List.mem_flatMap.mp h
    obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hx
    have hu : x = u := congrArg Prod.fst hxy
    have hv : y = v := congrArg Prod.snd hxy
    subst x
    subst y
    obtain ⟨hadj, hlt⟩ := List.mem_filter.mp hy
    exact ⟨hadj, of_decide_eq_true hlt⟩
  · rintro ⟨hadj, hlt⟩
    exact List.mem_flatMap.mpr ⟨u, List.mem_finRange u, List.mem_map.mpr
      ⟨v, List.mem_filter.mpr ⟨hadj, decide_eq_true hlt⟩, rfl⟩⟩

/-- Adjacency in the witness is precisely membership in the supplied undirected edge list. -/
theorem witness_adj_iff (u v : Vertex) :
    witness.Adj u v ↔ (u, v) ∈ witnessEdges ∨ (v, u) ∈ witnessEdges := by
  constructor
  · intro h
    rcases lt_or_gt_of_ne h.ne with huv | hvu
    · exact Or.inl ((mem_witnessEdges_iff u v).mpr ⟨h, huv⟩)
    · exact Or.inr ((mem_witnessEdges_iff v u).mpr ⟨h.symm, hvu⟩)
  · rintro (h | h)
    · exact ((mem_witnessEdges_iff u v).mp h).1
    · exact ((mem_witnessEdges_iff v u).mp h).1.symm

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

/-- The witness is a connected simple cubic graph on forty vertices. -/
theorem witness_in_class : InClass witness := ⟨witness_distances.1, witness_cubic⟩

/-- The largest actual shortest-path distance in the witness is five. -/
theorem witness_diam : witness.diam = 5 := by
  apply le_antisymm
  · obtain ⟨u, v, h⟩ := witness.exists_dist_eq_diam
    rw [← h, witness_distances.2]
    exact (entryCheck_spec u v).2.1
  · have h := witness.dist_le_diam (witness.connected_iff_ediam_ne_top.mp witness_distances.1)
      (u := 15) (v := 1)
    rw [witness_distances.2] at h
    have hlabel : label 15 1 = 5 := by decide +kernel
    simpa [hlabel] using h

private theorem sum_vertices (f : Vertex → ℕ) :
    ((vertices.map f).sum) = ∑ u : Vertex, f u := by
  simp only [vertices, ← List.sum_toFinset f (List.nodup_finRange 40), List.toFinset_finRange]

private def expectedRowTotal (v : Vertex) : ℕ :=
  (#[0, 3, 7, 9, 12, 17, 20, 20, 28, 28, 31, 31, 42, 38, 44, 47, 50, 57, 59, 58, 62, 71, 67, 71, 79, 77, 81, 90, 86, 93, 94, 96, 102, 108, 110, 112, 114, 118, 119, 123] : Array ℕ).getD v.val 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem row_total (v : Vertex) :
    (vertices.map fun u => if u < v then label u v else 0).sum = expectedRowTotal v := by
  fin_cases v <;> decide +kernel

private theorem sum_row_totals : (vertices.map expectedRowTotal).sum = 2474 := by
  decide +kernel

/-- The unordered sum of actual shortest-path distances in the witness is 2474. -/
theorem witness_wiener : wiener witness = 2474 := by
  unfold wiener
  rw [Finset.sum_comm]
  simp_rw [witness_distances.2, ← sum_vertices, row_total]
  exact sum_row_totals

end D5.S3.Combinatorics.Graph.Distances.PrizmicOrder40
