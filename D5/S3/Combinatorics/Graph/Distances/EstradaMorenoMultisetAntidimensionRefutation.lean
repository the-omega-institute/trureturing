/- GID: D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Metric]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation.claim; result=D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation.result; claim=D5/S3/Combinatorics/Graph/Distances/EstradaMorenoMultisetAntidimensionRefutation.claim
   digest: A ten-vertex graph refutes the multiset antidimension lower bound of two. -/

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fin.VecNotation

/-!
# A counterexample to the multiset antidimension lower bound

Estrada-Moreno et al., arXiv:2507.08433v1, §6, second question, with the
order restriction from §3.1. The witness is the graph from issue #44208.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Graph.Distances.EstradaMorenoMultisetAntidimensionRefutation

/-- The multiset has one copy of the distance to each vertex of S. -/
private noncomputable def distanceMultiset {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (v : V) : Multiset ℕ :=
  S.val.map (G.dist v)

/-- The class of v under distance-multiset equality in the complement of S. -/
private noncomputable def outsideClass {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (v : V) : Finset V := by
  classical
  exact (Finset.univ \ S).filter fun w => distanceMultiset G S w = distanceMultiset G S v

/-- Every finite simple connected graph of order at least three has a nonempty proper
set whose outside distance-multiset classes all contain at least two vertices.
Fin n gives a labeling of an arbitrary graph of order n. -/
def claim : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ G : SimpleGraph (Fin n), G.Connected →
    ∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
      ∀ v : Fin n, v ∉ S → 2 ≤ (outsideClass G S v).card

private abbrev Vertex := Fin 10

/-- Each undirected edge is listed in one orientation. -/
private def edges : List (Vertex × Vertex) :=
  [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
   (1, 2), (2, 3), (3, 4), (4, 5),
   (3, 6), (4, 7), (5, 8), (8, 9)]

private def graph : SimpleGraph Vertex where
  Adj u v := (u, v) ∈ edges ∨ (v, u) ∈ edges
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨by decide⟩

private instance (u v : Vertex) : Decidable (graph.Adj u v) := by
  change Decidable ((u, v) ∈ edges ∨ (v, u) ∈ edges)
  infer_instance

/-- Rows and columns follow the numerical order of the vertices. -/
private def distanceTable (u v : Vertex) : ℕ :=
  (![![0, 1, 1, 1, 1, 1, 2, 2, 2, 3],
     ![1, 0, 1, 2, 2, 2, 3, 3, 3, 4],
     ![1, 1, 0, 1, 2, 2, 2, 3, 3, 4],
     ![1, 2, 1, 0, 1, 2, 1, 2, 3, 4],
     ![1, 2, 2, 1, 0, 1, 2, 1, 2, 3],
     ![1, 2, 2, 2, 1, 0, 3, 2, 1, 2],
     ![2, 3, 2, 1, 2, 3, 0, 3, 4, 5],
     ![2, 3, 3, 2, 1, 2, 3, 0, 3, 4],
     ![2, 3, 3, 3, 2, 1, 4, 3, 0, 1],
     ![3, 4, 4, 4, 3, 2, 5, 4, 1, 0]] : Vertex → Vertex → ℕ) u v

private theorem distance_table_self : ∀ u, distanceTable u u = 0 := by decide

private def isNextVertex (u target v : Vertex) : Bool :=
  decide (graph.Adj u v ∧ distanceTable v target + 1 = distanceTable u target)

/-- Choose the first neighbor whose entry for the target is one smaller. -/
private def nextVertex (u target : Vertex) : Vertex :=
  ((List.finRange 10).find? (isNextVertex u target)).getD u

private theorem next_vertex_check :
    ∀ u target, u ≠ target → isNextVertex u target (nextVertex u target) = true := by
  decide

/-- Construct a walk of the listed length by decreasing the entry at every step. -/
private def shortestWalk (u target : Vertex) :
    {p : graph.Walk u target // p.length = distanceTable u target} := by
  if h : u = target then
    subst target
    exact ⟨.nil, (distance_table_self u).symm⟩
  else
    have step := of_decide_eq_true (next_vertex_check u target h)
    have decreases : distanceTable (nextVertex u target) target < distanceTable u target := by
      rw [← step.2]
      exact Nat.lt_succ_self _
    let tail := shortestWalk (nextVertex u target) target
    exact ⟨.cons step.1 tail.val, (congrArg (· + 1) tail.property).trans step.2⟩
termination_by distanceTable u target
decreasing_by exact decreases

private theorem graph_connected : graph.Connected where
  preconnected u v := ⟨(shortestWalk u v).val⟩
  nonempty := ⟨0⟩

/-- The target column decreases by at most one along each oriented edge. -/
private theorem distance_table_edge_le :
    ∀ target u v, graph.Adj u v → distanceTable u target ≤ distanceTable v target + 1 := by
  decide

private theorem distance_table_le_walk_length {u target : Vertex} (p : graph.Walk u target) :
    distanceTable u target ≤ p.length := by
  induction p with
  | nil => exact Nat.le_of_eq (distance_table_self _)
  | @cons u v target edge tail ih =>
      calc
        distanceTable u target ≤ distanceTable v target + 1 :=
          distance_table_edge_le target u v edge
        _ ≤ tail.length + 1 := Nat.add_le_add_right ih 1

private theorem dist_eq_distance_table (u v : Vertex) : graph.dist u v = distanceTable u v := by
  refine le_antisymm ?_ ?_
  · exact (SimpleGraph.dist_le (shortestWalk u v).val).trans_eq (shortestWalk u v).property
  · obtain ⟨p, hp⟩ := graph_connected.exists_walk_length_eq_dist u v
    exact (distance_table_le_walk_length p).trans_eq hp

/-- The multiplicity of distance k from v to S. -/
private def histogram {V : Type*} (d : V → V → ℕ) (S : Finset V) (v : V) (k : ℕ) : ℕ :=
  (S.filter fun s => d v s = k).card

private def vertices : List Vertex := List.finRange 10

private def outsideVertices (inside : List Vertex) : List Vertex :=
  vertices.filter fun v => !inside.contains v

private def checkSubset (inside : List Vertex) : Bool :=
  let outside := outsideVertices inside
  inside.isEmpty || outside.isEmpty || outside.any fun v =>
    outside.all fun w =>
      (w == v) || (List.finRange 6).any fun k =>
        (inside.countP fun s => decide (distanceTable v s = k.val)) !=
          (inside.countP fun s => decide (distanceTable w s = k.val))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
private theorem check_all : vertices.sublists.all checkSubset = true := by
  decide +kernel

/-- Every nonempty proper set has an outside vertex whose histogram is unique. -/
private theorem singleton_histogram :
    ∀ S : Finset Vertex, S.Nonempty → S ≠ Finset.univ →
      ∃ v : Vertex, v ∉ S ∧ ∀ w : Vertex, w ∉ S → w ≠ v →
        ∃ k : Fin 6, histogram distanceTable S v k ≠ histogram distanceTable S w k := by
  intro S hNonempty hProper
  let inside := vertices.filter fun v => decide (v ∈ S)
  have hSublist : inside.Sublist vertices := List.filter_sublist
  have hNodup : inside.Nodup := (List.nodup_finRange 10).sublist hSublist
  have hInside (v : Vertex) : v ∈ inside ↔ v ∈ S := by
    simp [inside, vertices, List.mem_finRange]
  have hOutside (v : Vertex) : v ∈ outsideVertices inside ↔ v ∉ S := by
    simp [outsideVertices, vertices, List.mem_finRange, hInside]
  have hFinset : inside.toFinset = S := by
    ext v
    simpa using hInside v
  have hCount (v : Vertex) (k : Fin 6) :
      (inside.countP fun s => decide (distanceTable v s = k.val)) =
        histogram distanceTable S v k := by
    rw [← hFinset]
    simpa [histogram] using
      (hNodup.card_eq_countP (P := fun s => distanceTable v s = k.val)).symm
  have hCheck := List.all_eq_true.mp check_all inside (List.mem_sublists.mpr hSublist)
  simp only [checkSubset, Bool.or_eq_true, List.isEmpty_iff, List.any_eq_true,
    List.all_eq_true, beq_iff_eq, bne_iff_ne, hOutside, hCount] at hCheck
  rcases hCheck with (hEmpty | hFull) | ⟨v, hv, hDistinct⟩
  · obtain ⟨v, hv⟩ := hNonempty
    have := (hInside v).mpr hv
    simp [hEmpty] at this
  · apply (hProper ?_).elim
    ext v
    by_cases hv : v ∈ S
    · simp [hv]
    · have := (hOutside v).mpr hv
      simp [hFull] at this
  · exact ⟨v, hv, fun w hw hne => by simpa [hne, List.mem_finRange] using hDistinct w hw⟩

private theorem count_distance_multiset {V : Type*} (G : SimpleGraph V) (S : Finset V)
    (v : V) (k : ℕ) : (distanceMultiset G S v).count k = histogram G.dist S v k := by
  change (S.val.map (G.dist v)).count k = (S.val.filter fun s => G.dist v s = k).card
  rw [Multiset.count_map]
  exact congrArg Multiset.card (Multiset.filter_congr fun _ _ => eq_comm)

private theorem singleton_distance_class (S : Finset Vertex) (hNonempty : S.Nonempty)
    (hProper : S ≠ Finset.univ) :
    ∃ v : Vertex, v ∉ S ∧ outsideClass graph S v = {v} := by
  have hDist : graph.dist = distanceTable :=
    funext fun u => funext (dist_eq_distance_table u)
  obtain ⟨v, hv, hUnique⟩ := singleton_histogram S hNonempty hProper
  refine ⟨v, hv, ?_⟩
  ext w
  simp only [outsideClass, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hw, hEq⟩
    by_contra hne
    obtain ⟨k, hk⟩ := hUnique w hw hne
    have hCount : (distanceMultiset graph S w).count (k : ℕ) =
        (distanceMultiset graph S v).count (k : ℕ) :=
      congrArg (fun m : Multiset ℕ => m.count (k : ℕ)) hEq
    simp only [count_distance_multiset, hDist] at hCount
    exact hk hCount.symm
  · rintro rfl
    exact ⟨hv, rfl⟩

/-- The ten-vertex witness has a singleton outside class for every eligible set. -/
theorem result : ¬ claim := by
  intro h
  obtain ⟨S, hNonempty, hProper, hClasses⟩ := h 10 (by decide) graph graph_connected
  obtain ⟨v, hv, hSingleton⟩ := singleton_distance_class S hNonempty hProper
  have hSize := hClasses v hv
  rw [hSingleton, Finset.card_singleton] at hSize
  exact (by decide : ¬ 2 ≤ (1 : ℕ)) hSize

end D5.S3.Combinatorics.Graph.Distances.EstradaMorenoMultisetAntidimensionRefutation
