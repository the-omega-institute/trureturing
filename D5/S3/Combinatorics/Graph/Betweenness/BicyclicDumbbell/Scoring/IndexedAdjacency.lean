/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scoring/IndexedAdjacency
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Compute indexed adjacency through the code vertex order and edge list. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.SparseRemaining

open MostafaSubdivision MostafaSparseGeodesics
open scoped Sym2

namespace MostafaIndexedAdjacency

def orderedEdges {k m : ℕ} (c : Code k m) : List (c.Vertex × c.Vertex) :=
  (List.finRange m).flatMap fun i => (c.trace i).zip (c.trace i).tail

theorem mem_orderedEdges_iff {k m : ℕ} (c : Code k m) (u v : c.Vertex) :
    (∃ i, s(u,v) ∈ c.edgeList i) ↔
      (u,v) ∈ orderedEdges c ∨ (v,u) ∈ orderedEdges c := by
  have hi (i : Fin m) :
      s(u,v) ∈ c.edgeList i ↔
        (u,v) ∈ (c.trace i).zip (c.trace i).tail ∨
        (v,u) ∈ (c.trace i).zip (c.trace i).tail := by
    have he : c.edgeList i =
        ((c.trace i).zip (c.trace i).tail).map (fun p => s(p.1, p.2)) := by
      simp [Code.edgeList, List.zip, List.map_zipWith]
    rw [he, List.mem_map]
    constructor
    · rintro ⟨⟨a,b⟩, hm, heq⟩
      rcases Sym2.eq_iff.mp heq with h | h
      · exact Or.inl (h.1 ▸ h.2 ▸ hm)
      · exact Or.inr (h.1 ▸ h.2 ▸ hm)
    · rintro (h | h)
      · exact ⟨(u,v), h, rfl⟩
      · exact ⟨(v,u), h, Sym2.eq_swap⟩
  simp only [orderedEdges, List.mem_flatMap, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i,h⟩
    exact ((hi i).mp h).imp (fun h => ⟨i,h⟩) (fun h => ⟨i,h⟩)
  · rintro (⟨i,h⟩ | ⟨i,h⟩)
    · exact ⟨i,(hi i).mpr (Or.inl h)⟩
    · exact ⟨i,(hi i).mpr (Or.inr h)⟩

def predecessorsFrom {k m : ℕ} (c : Code k m)
    (vs : Vector c.Vertex (Fintype.card c.Vertex))
    (es : List (c.Vertex × c.Vertex)) :
    Vector (List (Fin (Fintype.card c.Vertex))) (Fintype.card c.Vertex) :=
  let js := List.finRange (Fintype.card c.Vertex)
  Vector.ofFn fun t =>
    let v := vs.get t
    js.filter fun s =>
      let u := vs.get s
      decide (u ≠ v ∧ ((u,v) ∈ es ∨ (v,u) ∈ es))

theorem predecessorsFrom_eq {k m : ℕ} (c : Code k m) :
    letI := MostafaLeaf.codeOrder c
    predecessorsFrom c (vertexVector c.Vertex) (orderedEdges c) =
      indexedPredecessors c.graph := by
  let := MostafaLeaf.codeOrder c
  apply Vector.ext
  intro j hj
  change (predecessorsFrom c (vertexVector c.Vertex) (orderedEdges c)).get ⟨j,hj⟩ =
    (indexedPredecessors c.graph).get ⟨j,hj⟩
  rw [indexedPredecessors_get]
  simp only [predecessorsFrom, Vector.get_ofFn]
  apply List.filter_congr
  intro s _
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, Code.graph, mem_orderedEdges_iff]

end MostafaIndexedAdjacency
