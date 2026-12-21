/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1764N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1764 through 1775. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1764N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1764 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 1, 5].get⟩

private def adj1764 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 9], [1, 6], [2, 8, 10], [2, 8, 14], [3, 7], [6, 9], [4, 5], [2, 7], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1764 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 2), (5, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 2), (4, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 2), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 2), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (0, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 2), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (1, 1), (5, 2), (4, 2), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 2), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (4, 3), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (3, 1), (3, 1), (7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (4, 3), (2, 1), (6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (1, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1764 : Vector Nat 15 := #v[0, 78, 303, 144, 155, 155, 198, 240, 15, 270, 90, 46, 24, 46, 90]

private theorem bfs1764 : bfsCheck 15 (adjData adj1764) (witnessData witness1764) = true := Eq.refl true

private theorem scores1764 : scoresCheck 15 6 (witnessData witness1764) scaled1764.toList = true := Eq.refl true

private theorem margin1764 : marginCheck 15 (adjData adj1764) scaled1764.toList = true := Eq.refl true

private def vertices1764 : Vector code1764.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1764.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1764.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1764.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1764.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1764.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1764.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1764.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1764.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1764.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1764.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1764.extra 4))⟩]

private def edges1764 : List (code1764.Vertex × code1764.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1764.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1764.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1764.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1764.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1764.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1764.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1764.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1764.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1764.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1764.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1764.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1764.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1764.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1764.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1764.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1764.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1764.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1764.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1764.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1764.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1764.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1764.extra 4))⟩, Sum.inl 3)]

private theorem increasing1764 : MostafaCompact.increasing (vertices1764.toList.map (vertexKey code1764)) = true := Eq.refl true

private theorem verticesChecked1764 : (letI := codeOrder code1764; vertexVector code1764.Vertex) = vertices1764 :=
  vertexVector_of_increasing code1764 vertices1764 increasing1764

private theorem edgesChecked1764 : ((orderedEdges code1764) == edges1764) = true := Eq.refl true

private theorem adjRaw1764 : ((predecessorsFrom code1764 vertices1764 edges1764).toList == adj1764.toList) = true := Eq.refl true

private theorem adjChecked1764 : (letI := codeOrder code1764; indexedPredecessors code1764.graph) = adj1764 := by
  rw [← predecessorsFrom_eq, verticesChecked1764, beq_iff_eq.mp edgesChecked1764]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1764)

private theorem serial1764 : serialCode code1764 = [21, 288, 304, 561, 565] := Eq.refl [21, 288, 304, 561, 565]

private theorem decoded1764 : decodeKey 4 [21, 288, 304, 561, 565] = some code1764 := by
  rw [← serial1764]
  exact decodeKey_serial code1764 (by decide) (by decide +kernel)

private def code1765 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 2, 4].get⟩

private def adj1765 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 10], [1, 6], [2, 8, 11], [2, 9, 14], [3, 7], [6, 10], [4, 9], [5, 8], [2, 7], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1765 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 1), (8, 1), (5, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 1), (7, 1), (4, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 1), (6, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 1), (5, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 1), (4, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (6, 1), (5, 1), (3, 1), (4, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 1), (4, 2), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1765 : Vector Nat 15 := #v[0, 26, 102, 48, 52, 52, 66, 80, 5, 5, 90, 22, 7, 7, 22]

private theorem bfs1765 : bfsCheck 15 (adjData adj1765) (witnessData witness1765) = true := Eq.refl true

private theorem scores1765 : scoresCheck 15 2 (witnessData witness1765) scaled1765.toList = true := Eq.refl true

private theorem margin1765 : marginCheck 15 (adjData adj1765) scaled1765.toList = true := Eq.refl true

private def vertices1765 : Vector code1765.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1765.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1765.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1765.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1765.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1765.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1765.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1765.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1765.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1765.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1765.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1765.extra 4))⟩]

private def edges1765 : List (code1765.Vertex × code1765.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1765.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1765.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1765.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1765.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1765.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1765.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1765.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1765.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1765.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1765.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1765.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1765.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1765.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1765.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1765.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1765.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1765.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1765.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1765.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1765.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1765.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1765.extra 4))⟩, Sum.inl 3)]

private theorem increasing1765 : MostafaCompact.increasing (vertices1765.toList.map (vertexKey code1765)) = true := Eq.refl true

private theorem verticesChecked1765 : (letI := codeOrder code1765; vertexVector code1765.Vertex) = vertices1765 :=
  vertexVector_of_increasing code1765 vertices1765 increasing1765

private theorem edgesChecked1765 : ((orderedEdges code1765) == edges1765) = true := Eq.refl true

private theorem adjRaw1765 : ((predecessorsFrom code1765 vertices1765 edges1765).toList == adj1765.toList) = true := Eq.refl true

private theorem adjChecked1765 : (letI := codeOrder code1765; indexedPredecessors code1765.graph) = adj1765 := by
  rw [← predecessorsFrom_eq, verticesChecked1765, beq_iff_eq.mp edgesChecked1765]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1765)

private theorem serial1765 : serialCode code1765 = [21, 288, 304, 562, 564] := Eq.refl [21, 288, 304, 562, 564]

private theorem decoded1765 : decodeKey 4 [21, 288, 304, 562, 564] = some code1765 := by
  rw [← serial1765]
  exact decodeKey_serial code1765 (by decide) (by decide +kernel)

private def code1766 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 3, 3].get⟩

private def adj1766 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 11], [1, 6], [2, 8, 12], [2, 10, 14], [3, 7], [6, 11], [4, 9], [8, 10], [5, 9], [2, 7], [4, 13], [12, 14], [5, 13]]

private def witness1766 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 1), (9, 2), (8, 1), (5, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (0, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 3)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (2, 1), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (1, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 3), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 2), (5, 1), (4, 1), (2, 1), (3, 1), (4, 3), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (2, 1), (6, 2), (5, 2), (3, 1), (4, 2), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (1, 1), (5, 1), (4, 1), (4, 3), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1766 : Vector Nat 15 := #v[0, 78, 310, 144, 161, 161, 198, 240, 41, 16, 41, 270, 41, 16, 41]

private theorem bfs1766 : bfsCheck 15 (adjData adj1766) (witnessData witness1766) = true := Eq.refl true

private theorem scores1766 : scoresCheck 15 6 (witnessData witness1766) scaled1766.toList = true := Eq.refl true

private theorem margin1766 : marginCheck 15 (adjData adj1766) scaled1766.toList = true := Eq.refl true

private def vertices1766 : Vector code1766.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1766.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1766.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1766.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1766.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1766.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1766.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1766.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1766.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1766.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1766.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1766.extra 4))⟩]

private def edges1766 : List (code1766.Vertex × code1766.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1766.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1766.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1766.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1766.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1766.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1766.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1766.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1766.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1766.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1766.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1766.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1766.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1766.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1766.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1766.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1766.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1766.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1766.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1766.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1766.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1766.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1766.extra 4))⟩, Sum.inl 3)]

private theorem increasing1766 : MostafaCompact.increasing (vertices1766.toList.map (vertexKey code1766)) = true := Eq.refl true

private theorem verticesChecked1766 : (letI := codeOrder code1766; vertexVector code1766.Vertex) = vertices1766 :=
  vertexVector_of_increasing code1766 vertices1766 increasing1766

private theorem edgesChecked1766 : ((orderedEdges code1766) == edges1766) = true := Eq.refl true

private theorem adjRaw1766 : ((predecessorsFrom code1766 vertices1766 edges1766).toList == adj1766.toList) = true := Eq.refl true

private theorem adjChecked1766 : (letI := codeOrder code1766; indexedPredecessors code1766.graph) = adj1766 := by
  rw [← predecessorsFrom_eq, verticesChecked1766, beq_iff_eq.mp edgesChecked1766]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1766)

private theorem serial1766 : serialCode code1766 = [21, 288, 304, 563, 563] := Eq.refl [21, 288, 304, 563, 563]

private theorem decoded1766 : decodeKey 4 [21, 288, 304, 563, 563] = some code1766 := by
  rw [← serial1766]
  exact decodeKey_serial code1766 (by decide) (by decide +kernel)

private def code1767 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 0, 5].get⟩

private def adj1767 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 7, 14], [3, 8], [2, 5], [6, 9], [2, 8], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1767 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 2), (3, 1), (7, 1), (4, 1), (5, 1), (8, 1), (9, 1), (10, 1), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 2), (2, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 1), (9, 1), (9, 2), (8, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 2), (1, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 1), (8, 2), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (0, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (0, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (1, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (6, 1), (4, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (3, 1), (3, 1), (7, 1), (4, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (3, 1), (2, 1), (7, 2), (3, 1), (6, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1767 : Vector Nat 15 := #v[0, 26, 99, 48, 73, 43, 66, 21, 80, 90, 36, 20, 6, 8, 24]

private theorem bfs1767 : bfsCheck 15 (adjData adj1767) (witnessData witness1767) = true := Eq.refl true

private theorem scores1767 : scoresCheck 15 2 (witnessData witness1767) scaled1767.toList = true := Eq.refl true

private theorem margin1767 : marginCheck 15 (adjData adj1767) scaled1767.toList = true := Eq.refl true

private def vertices1767 : Vector code1767.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1767.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1767.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1767.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1767.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1767.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1767.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1767.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1767.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1767.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1767.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1767.extra 4))⟩]

private def edges1767 : List (code1767.Vertex × code1767.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1767.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1767.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1767.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1767.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1767.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1767.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1767.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1767.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1767.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1767.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1767.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1767.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1767.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1767.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1767.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1767.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1767.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1767.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1767.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1767.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1767.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1767.extra 4))⟩, Sum.inl 3)]

private theorem increasing1767 : MostafaCompact.increasing (vertices1767.toList.map (vertexKey code1767)) = true := Eq.refl true

private theorem verticesChecked1767 : (letI := codeOrder code1767; vertexVector code1767.Vertex) = vertices1767 :=
  vertexVector_of_increasing code1767 vertices1767 increasing1767

private theorem edgesChecked1767 : ((orderedEdges code1767) == edges1767) = true := Eq.refl true

private theorem adjRaw1767 : ((predecessorsFrom code1767 vertices1767 edges1767).toList == adj1767.toList) = true := Eq.refl true

private theorem adjChecked1767 : (letI := codeOrder code1767; indexedPredecessors code1767.graph) = adj1767 := by
  rw [← predecessorsFrom_eq, verticesChecked1767, beq_iff_eq.mp edgesChecked1767]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1767)

private theorem serial1767 : serialCode code1767 = [21, 288, 305, 560, 565] := Eq.refl [21, 288, 305, 560, 565]

private theorem decoded1767 : decodeKey 4 [21, 288, 305, 560, 565] = some code1767 := by
  rw [← serial1767]
  exact decodeKey_serial code1767 (by decide) (by decide +kernel)

private def code1768 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 1, 4].get⟩

private def adj1768 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 9, 11], [7, 9, 14], [3, 8], [2, 5], [6, 10], [4, 5], [2, 8], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1768 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (8, 1), (5, 1), (8, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (7, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (6, 1), (4, 2), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (3, 1), (2, 1), (7, 2), (3, 1), (6, 2), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 1), (1, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1768 : Vector Nat 15 := #v[0, 26, 101, 48, 58, 34, 66, 35, 80, 6, 90, 28, 13, 7, 16]

private theorem bfs1768 : bfsCheck 15 (adjData adj1768) (witnessData witness1768) = true := Eq.refl true

private theorem scores1768 : scoresCheck 15 2 (witnessData witness1768) scaled1768.toList = true := Eq.refl true

private theorem margin1768 : marginCheck 15 (adjData adj1768) scaled1768.toList = true := Eq.refl true

private def vertices1768 : Vector code1768.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1768.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1768.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1768.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1768.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1768.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1768.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1768.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1768.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1768.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1768.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1768.extra 4))⟩]

private def edges1768 : List (code1768.Vertex × code1768.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1768.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1768.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1768.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1768.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1768.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1768.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1768.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1768.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1768.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1768.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1768.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1768.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1768.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1768.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1768.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1768.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1768.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1768.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1768.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1768.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1768.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1768.extra 4))⟩, Sum.inl 3)]

private theorem increasing1768 : MostafaCompact.increasing (vertices1768.toList.map (vertexKey code1768)) = true := Eq.refl true

private theorem verticesChecked1768 : (letI := codeOrder code1768; vertexVector code1768.Vertex) = vertices1768 :=
  vertexVector_of_increasing code1768 vertices1768 increasing1768

private theorem edgesChecked1768 : ((orderedEdges code1768) == edges1768) = true := Eq.refl true

private theorem adjRaw1768 : ((predecessorsFrom code1768 vertices1768 edges1768).toList == adj1768.toList) = true := Eq.refl true

private theorem adjChecked1768 : (letI := codeOrder code1768; indexedPredecessors code1768.graph) = adj1768 := by
  rw [← predecessorsFrom_eq, verticesChecked1768, beq_iff_eq.mp edgesChecked1768]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1768)

private theorem serial1768 : serialCode code1768 = [21, 288, 305, 561, 564] := Eq.refl [21, 288, 305, 561, 564]

private theorem decoded1768 : decodeKey 4 [21, 288, 305, 561, 564] = some code1768 := by
  rw [← serial1768]
  exact decodeKey_serial code1768 (by decide) (by decide +kernel)

private def code1769 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 2, 3].get⟩

private def adj1769 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 11], [1, 6], [2, 9, 12], [7, 10, 14], [3, 8], [2, 5], [6, 11], [4, 10], [5, 9], [2, 8], [4, 13], [12, 14], [5, 13]]

private def witness1769 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (8, 1), (9, 2), (5, 1), (8, 1), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (7, 1), (8, 2), (4, 1), (7, 1), (8, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (3, 1), (6, 1), (7, 1), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (3, 2), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (2, 1), (5, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (1, 1), (4, 1), (5, 1), (5, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 2), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (1, 1), (0, 1), (4, 2), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (2, 1), (6, 1), (3, 1), (5, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 1), (1, 1), (6, 1), (2, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1769 : Vector Nat 15 := #v[0, 26, 102, 48, 58, 34, 66, 36, 80, 12, 6, 90, 20, 6, 8]

private theorem bfs1769 : bfsCheck 15 (adjData adj1769) (witnessData witness1769) = true := Eq.refl true

private theorem scores1769 : scoresCheck 15 2 (witnessData witness1769) scaled1769.toList = true := Eq.refl true

private theorem margin1769 : marginCheck 15 (adjData adj1769) scaled1769.toList = true := Eq.refl true

private def vertices1769 : Vector code1769.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1769.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1769.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1769.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1769.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1769.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1769.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1769.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1769.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1769.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1769.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1769.extra 4))⟩]

private def edges1769 : List (code1769.Vertex × code1769.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1769.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1769.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1769.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1769.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1769.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1769.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1769.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1769.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1769.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1769.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1769.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1769.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1769.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1769.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1769.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1769.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1769.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1769.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1769.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1769.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1769.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1769.extra 4))⟩, Sum.inl 3)]

private theorem increasing1769 : MostafaCompact.increasing (vertices1769.toList.map (vertexKey code1769)) = true := Eq.refl true

private theorem verticesChecked1769 : (letI := codeOrder code1769; vertexVector code1769.Vertex) = vertices1769 :=
  vertexVector_of_increasing code1769 vertices1769 increasing1769

private theorem edgesChecked1769 : ((orderedEdges code1769) == edges1769) = true := Eq.refl true

private theorem adjRaw1769 : ((predecessorsFrom code1769 vertices1769 edges1769).toList == adj1769.toList) = true := Eq.refl true

private theorem adjChecked1769 : (letI := codeOrder code1769; indexedPredecessors code1769.graph) = adj1769 := by
  rw [← predecessorsFrom_eq, verticesChecked1769, beq_iff_eq.mp edgesChecked1769]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1769)

private theorem serial1769 : serialCode code1769 = [21, 288, 305, 562, 563] := Eq.refl [21, 288, 305, 562, 563]

private theorem decoded1769 : decodeKey 4 [21, 288, 305, 562, 563] = some code1769 := by
  rw [← serial1769]
  exact decodeKey_serial code1769 (by decide) (by decide +kernel)

private def code1770 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 2, 0, 4].get⟩

private def adj1770 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 11], [4, 8, 14], [3, 9], [2, 8], [5, 7], [6, 10], [2, 9], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1770 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (8, 1), (4, 1), (5, 1), (8, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (7, 1), (3, 1), (4, 1), (7, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (6, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (5, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 2), (6, 1), (4, 1), (4, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (3, 2), (2, 1), (7, 2), (4, 1), (3, 1), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1770 : Vector Nat 15 := #v[0, 26, 102, 48, 81, 39, 66, 14, 6, 80, 90, 28, 11, 5, 16]

private theorem bfs1770 : bfsCheck 15 (adjData adj1770) (witnessData witness1770) = true := Eq.refl true

private theorem scores1770 : scoresCheck 15 2 (witnessData witness1770) scaled1770.toList = true := Eq.refl true

private theorem margin1770 : marginCheck 15 (adjData adj1770) scaled1770.toList = true := Eq.refl true

private def vertices1770 : Vector code1770.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1770.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1770.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1770.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1770.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1770.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1770.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1770.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1770.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1770.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1770.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1770.extra 4))⟩]

private def edges1770 : List (code1770.Vertex × code1770.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1770.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1770.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1770.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1770.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1770.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1770.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1770.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1770.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1770.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1770.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1770.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1770.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1770.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1770.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1770.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1770.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1770.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1770.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1770.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1770.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1770.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1770.extra 4))⟩, Sum.inl 3)]

private theorem increasing1770 : MostafaCompact.increasing (vertices1770.toList.map (vertexKey code1770)) = true := Eq.refl true

private theorem verticesChecked1770 : (letI := codeOrder code1770; vertexVector code1770.Vertex) = vertices1770 :=
  vertexVector_of_increasing code1770 vertices1770 increasing1770

private theorem edgesChecked1770 : ((orderedEdges code1770) == edges1770) = true := Eq.refl true

private theorem adjRaw1770 : ((predecessorsFrom code1770 vertices1770 edges1770).toList == adj1770.toList) = true := Eq.refl true

private theorem adjChecked1770 : (letI := codeOrder code1770; indexedPredecessors code1770.graph) = adj1770 := by
  rw [← predecessorsFrom_eq, verticesChecked1770, beq_iff_eq.mp edgesChecked1770]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1770)

private theorem serial1770 : serialCode code1770 = [21, 288, 306, 560, 564] := Eq.refl [21, 288, 306, 560, 564]

private theorem decoded1770 : decodeKey 4 [21, 288, 306, 560, 564] = some code1770 := by
  rw [← serial1770]
  exact decodeKey_serial code1770 (by decide) (by decide +kernel)

private def code1771 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 2, 1, 3].get⟩

private def adj1771 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 11], [1, 6], [2, 10, 12], [8, 10, 14], [3, 9], [2, 8], [5, 7], [6, 11], [4, 5], [2, 9], [4, 13], [12, 14], [5, 13]]

private def witness1771 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (9, 2), (3, 1), (7, 1), (8, 1), (4, 1), (8, 1), (5, 1), (8, 1), (9, 1), (10, 3)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (8, 2), (2, 1), (6, 1), (7, 1), (3, 1), (7, 1), (4, 1), (7, 1), (8, 1), (9, 3)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (7, 2), (1, 1), (5, 1), (6, 1), (2, 1), (6, 1), (3, 1), (6, 1), (7, 1), (8, 3)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (0, 1), (6, 2), (2, 1), (1, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (6, 2), (0, 1), (4, 1), (5, 1), (1, 1), (5, 1), (2, 1), (5, 1), (6, 1), (7, 3)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (0, 1), (4, 1), (1, 1), (4, 1), (5, 1), (6, 3)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (3, 2), (2, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 3)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 2), (5, 1), (3, 1), (4, 3), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (2, 1), (6, 1), (4, 2), (3, 1), (5, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(10, 3), (9, 3), (4, 3), (8, 3), (3, 2), (1, 1), (7, 3), (3, 1), (2, 1), (6, 3), (2, 1), (5, 3), (2, 1), (1, 1), (0, 1)]]

private def scaled1771 : Vector Nat 15 := #v[0, 78, 311, 144, 203, 77, 198, 82, 53, 240, 52, 270, 71, 28, 23]

private theorem bfs1771 : bfsCheck 15 (adjData adj1771) (witnessData witness1771) = true := Eq.refl true

private theorem scores1771 : scoresCheck 15 6 (witnessData witness1771) scaled1771.toList = true := Eq.refl true

private theorem margin1771 : marginCheck 15 (adjData adj1771) scaled1771.toList = true := Eq.refl true

private def vertices1771 : Vector code1771.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1771.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1771.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1771.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1771.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1771.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1771.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1771.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1771.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1771.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1771.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1771.extra 4))⟩]

private def edges1771 : List (code1771.Vertex × code1771.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1771.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1771.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1771.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1771.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1771.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1771.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1771.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1771.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1771.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1771.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1771.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1771.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1771.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1771.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1771.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1771.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1771.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1771.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1771.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1771.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1771.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1771.extra 4))⟩, Sum.inl 3)]

private theorem increasing1771 : MostafaCompact.increasing (vertices1771.toList.map (vertexKey code1771)) = true := Eq.refl true

private theorem verticesChecked1771 : (letI := codeOrder code1771; vertexVector code1771.Vertex) = vertices1771 :=
  vertexVector_of_increasing code1771 vertices1771 increasing1771

private theorem edgesChecked1771 : ((orderedEdges code1771) == edges1771) = true := Eq.refl true

private theorem adjRaw1771 : ((predecessorsFrom code1771 vertices1771 edges1771).toList == adj1771.toList) = true := Eq.refl true

private theorem adjChecked1771 : (letI := codeOrder code1771; indexedPredecessors code1771.graph) = adj1771 := by
  rw [← predecessorsFrom_eq, verticesChecked1771, beq_iff_eq.mp edgesChecked1771]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1771)

private theorem serial1771 : serialCode code1771 = [21, 288, 306, 561, 563] := Eq.refl [21, 288, 306, 561, 563]

private theorem decoded1771 : decodeKey 4 [21, 288, 306, 561, 563] = some code1771 := by
  rw [← serial1771]
  exact decodeKey_serial code1771 (by decide) (by decide +kernel)

private def code1772 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 2, 2, 2].get⟩

private def adj1772 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 12], [1, 6], [2, 10, 13], [8, 11, 14], [3, 9], [2, 8], [5, 7], [6, 12], [4, 11], [5, 10], [2, 9], [4, 14], [5, 13]]

private def witness1772 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (9, 1), (3, 1), (7, 1), (8, 1), (4, 1), (8, 1), (9, 1), (5, 1), (8, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (8, 1), (2, 1), (6, 1), (7, 1), (3, 1), (7, 1), (8, 1), (4, 1), (7, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (7, 1), (1, 1), (5, 1), (6, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (3, 2), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 2), (0, 1), (6, 1), (2, 1), (1, 1), (5, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (6, 1), (0, 1), (4, 1), (5, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (3, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (3, 1), (2, 1), (5, 1), (3, 2), (2, 1), (4, 1), (1, 1), (0, 1)]]

private def scaled1772 : Vector Nat 15 := #v[0, 26, 104, 48, 64, 16, 66, 30, 20, 80, 18, 6, 90, 18, 6]

private theorem bfs1772 : bfsCheck 15 (adjData adj1772) (witnessData witness1772) = true := Eq.refl true

private theorem scores1772 : scoresCheck 15 2 (witnessData witness1772) scaled1772.toList = true := Eq.refl true

private theorem margin1772 : marginCheck 15 (adjData adj1772) scaled1772.toList = true := Eq.refl true

private def vertices1772 : Vector code1772.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1772.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1772.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1772.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1772.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1772.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1772.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1772.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1772.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1772.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1772.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1772.extra 4))⟩]

private def edges1772 : List (code1772.Vertex × code1772.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1772.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1772.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1772.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1772.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1772.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1772.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1772.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1772.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1772.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1772.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1772.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1772.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1772.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1772.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1772.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1772.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1772.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1772.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1772.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1772.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1772.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1772.extra 4))⟩, Sum.inl 3)]

private theorem increasing1772 : MostafaCompact.increasing (vertices1772.toList.map (vertexKey code1772)) = true := Eq.refl true

private theorem verticesChecked1772 : (letI := codeOrder code1772; vertexVector code1772.Vertex) = vertices1772 :=
  vertexVector_of_increasing code1772 vertices1772 increasing1772

private theorem edgesChecked1772 : ((orderedEdges code1772) == edges1772) = true := Eq.refl true

private theorem adjRaw1772 : ((predecessorsFrom code1772 vertices1772 edges1772).toList == adj1772.toList) = true := Eq.refl true

private theorem adjChecked1772 : (letI := codeOrder code1772; indexedPredecessors code1772.graph) = adj1772 := by
  rw [← predecessorsFrom_eq, verticesChecked1772, beq_iff_eq.mp edgesChecked1772]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1772)

private theorem serial1772 : serialCode code1772 = [21, 288, 306, 562, 562] := Eq.refl [21, 288, 306, 562, 562]

private theorem decoded1772 : decodeKey 4 [21, 288, 306, 562, 562] = some code1772 := by
  rw [← serial1772]
  exact decodeKey_serial code1772 (by decide) (by decide +kernel)

private def code1773 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 3, 0, 3].get⟩

private def adj1773 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 11], [1, 6], [2, 5, 12], [4, 9, 14], [3, 10], [2, 8], [7, 9], [5, 8], [6, 11], [2, 10], [4, 13], [12, 14], [5, 13]]

private def witness1773 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (8, 1), (9, 2), (4, 1), (5, 1), (8, 1), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (7, 1), (8, 2), (3, 1), (4, 1), (7, 1), (8, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (6, 1), (7, 2), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (5, 1), (3, 2), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (5, 1), (6, 2), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 2), (4, 1), (3, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (1, 1), (6, 2), (2, 1), (1, 1), (0, 1), (5, 2), (4, 2), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 1), (4, 2), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (2, 1), (6, 1), (4, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (4, 2), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1773 : Vector Nat 15 := #v[0, 26, 106, 48, 75, 39, 66, 23, 11, 10, 80, 90, 18, 2, 6]

private theorem bfs1773 : bfsCheck 15 (adjData adj1773) (witnessData witness1773) = true := Eq.refl true

private theorem scores1773 : scoresCheck 15 2 (witnessData witness1773) scaled1773.toList = true := Eq.refl true

private theorem margin1773 : marginCheck 15 (adjData adj1773) scaled1773.toList = true := Eq.refl true

private def vertices1773 : Vector code1773.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1773.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1773.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1773.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1773.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1773.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1773.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1773.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1773.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1773.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1773.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1773.extra 4))⟩]

private def edges1773 : List (code1773.Vertex × code1773.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1773.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1773.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1773.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1773.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1773.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1773.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1773.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1773.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1773.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1773.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1773.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1773.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1773.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1773.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1773.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1773.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1773.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1773.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1773.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1773.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1773.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1773.extra 4))⟩, Sum.inl 3)]

private theorem increasing1773 : MostafaCompact.increasing (vertices1773.toList.map (vertexKey code1773)) = true := Eq.refl true

private theorem verticesChecked1773 : (letI := codeOrder code1773; vertexVector code1773.Vertex) = vertices1773 :=
  vertexVector_of_increasing code1773 vertices1773 increasing1773

private theorem edgesChecked1773 : ((orderedEdges code1773) == edges1773) = true := Eq.refl true

private theorem adjRaw1773 : ((predecessorsFrom code1773 vertices1773 edges1773).toList == adj1773.toList) = true := Eq.refl true

private theorem adjChecked1773 : (letI := codeOrder code1773; indexedPredecessors code1773.graph) = adj1773 := by
  rw [← predecessorsFrom_eq, verticesChecked1773, beq_iff_eq.mp edgesChecked1773]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1773)

private theorem serial1773 : serialCode code1773 = [21, 288, 307, 560, 563] := Eq.refl [21, 288, 307, 560, 563]

private theorem decoded1773 : decodeKey 4 [21, 288, 307, 560, 563] = some code1773 := by
  rw [← serial1773]
  exact decodeKey_serial code1773 (by decide) (by decide +kernel)

private def code1774 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 3, 1, 2].get⟩

private def adj1774 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 12], [1, 6], [2, 11, 13], [9, 11, 14], [3, 10], [2, 8], [7, 9], [5, 8], [6, 12], [4, 5], [2, 10], [4, 14], [5, 13]]

private def witness1774 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (9, 1), (3, 1), (7, 1), (8, 1), (9, 1), (4, 1), (8, 1), (5, 1), (8, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (8, 1), (2, 1), (6, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (7, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (7, 1), (1, 1), (5, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (6, 1), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (0, 1), (6, 1), (3, 1), (2, 1), (1, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (6, 1), (0, 1), (4, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (5, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 1), (1, 1), (6, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (4, 1), (5, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (3, 1), (3, 1), (2, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 1), (4, 2), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (4, 2), (3, 1), (2, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1)]]

private def scaled1774 : Vector Nat 15 := #v[0, 26, 106, 48, 64, 16, 66, 31, 19, 10, 80, 18, 90, 17, 5]

private theorem bfs1774 : bfsCheck 15 (adjData adj1774) (witnessData witness1774) = true := Eq.refl true

private theorem scores1774 : scoresCheck 15 2 (witnessData witness1774) scaled1774.toList = true := Eq.refl true

private theorem margin1774 : marginCheck 15 (adjData adj1774) scaled1774.toList = true := Eq.refl true

private def vertices1774 : Vector code1774.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1774.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1774.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1774.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1774.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1774.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1774.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1774.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1774.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1774.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1774.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1774.extra 4))⟩]

private def edges1774 : List (code1774.Vertex × code1774.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1774.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1774.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1774.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1774.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1774.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1774.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1774.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1774.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1774.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1774.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1774.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1774.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1774.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1774.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1774.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1774.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1774.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1774.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1774.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1774.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1774.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1774.extra 4))⟩, Sum.inl 3)]

private theorem increasing1774 : MostafaCompact.increasing (vertices1774.toList.map (vertexKey code1774)) = true := Eq.refl true

private theorem verticesChecked1774 : (letI := codeOrder code1774; vertexVector code1774.Vertex) = vertices1774 :=
  vertexVector_of_increasing code1774 vertices1774 increasing1774

private theorem edgesChecked1774 : ((orderedEdges code1774) == edges1774) = true := Eq.refl true

private theorem adjRaw1774 : ((predecessorsFrom code1774 vertices1774 edges1774).toList == adj1774.toList) = true := Eq.refl true

private theorem adjChecked1774 : (letI := codeOrder code1774; indexedPredecessors code1774.graph) = adj1774 := by
  rw [← predecessorsFrom_eq, verticesChecked1774, beq_iff_eq.mp edgesChecked1774]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1774)

private theorem serial1774 : serialCode code1774 = [21, 288, 307, 561, 562] := Eq.refl [21, 288, 307, 561, 562]

private theorem decoded1774 : decodeKey 4 [21, 288, 307, 561, 562] = some code1774 := by
  rw [← serial1774]
  exact decodeKey_serial code1774 (by decide) (by decide +kernel)

private def code1775 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 4, 0, 2].get⟩

private def adj1775 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 12], [1, 6], [2, 5, 13], [4, 11, 14], [3, 10], [2, 8], [7, 9], [8, 11], [6, 12], [5, 9], [2, 10], [4, 14], [5, 13]]

private def witness1775 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (8, 1), (9, 1), (4, 1), (9, 1), (5, 1), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (7, 1), (8, 1), (3, 1), (8, 1), (4, 1), (7, 1), (8, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (6, 1), (7, 1), (2, 1), (7, 1), (3, 1), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (5, 1), (3, 1), (3, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (5, 1), (6, 1), (1, 1), (6, 1), (2, 1), (5, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 1), (2, 1), (6, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (4, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (0, 1), (5, 1), (1, 1), (4, 1), (5, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (3, 1), (2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 2), (5, 1), (3, 1), (4, 1), (4, 2), (4, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 2), (1, 1), (6, 2), (4, 2), (4, 1), (3, 1), (5, 2), (2, 1), (4, 2), (1, 1), (0, 1)]]

private def scaled1775 : Vector Nat 15 := #v[0, 26, 108, 48, 67, 37, 66, 32, 18, 8, 80, 12, 90, 9, 3]

private theorem bfs1775 : bfsCheck 15 (adjData adj1775) (witnessData witness1775) = true := Eq.refl true

private theorem scores1775 : scoresCheck 15 2 (witnessData witness1775) scaled1775.toList = true := Eq.refl true

private theorem margin1775 : marginCheck 15 (adjData adj1775) scaled1775.toList = true := Eq.refl true

private def vertices1775 : Vector code1775.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1775.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1775.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1775.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1775.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1775.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1775.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1775.extra 0))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1775.extra 2))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1775.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1775.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1775.extra 4))⟩]

private def edges1775 : List (code1775.Vertex × code1775.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1775.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1775.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1775.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1775.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1775.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1775.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1775.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1775.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1775.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1775.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1775.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1775.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1775.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1775.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1775.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1775.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1775.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1775.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1775.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1775.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1775.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1775.extra 4))⟩, Sum.inl 3)]

private theorem increasing1775 : MostafaCompact.increasing (vertices1775.toList.map (vertexKey code1775)) = true := Eq.refl true

private theorem verticesChecked1775 : (letI := codeOrder code1775; vertexVector code1775.Vertex) = vertices1775 :=
  vertexVector_of_increasing code1775 vertices1775 increasing1775

private theorem edgesChecked1775 : ((orderedEdges code1775) == edges1775) = true := Eq.refl true

private theorem adjRaw1775 : ((predecessorsFrom code1775 vertices1775 edges1775).toList == adj1775.toList) = true := Eq.refl true

private theorem adjChecked1775 : (letI := codeOrder code1775; indexedPredecessors code1775.graph) = adj1775 := by
  rw [← predecessorsFrom_eq, verticesChecked1775, beq_iff_eq.mp edgesChecked1775]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1775)

private theorem serial1775 : serialCode code1775 = [21, 288, 308, 560, 562] := Eq.refl [21, 288, 308, 560, 562]

private theorem decoded1775 : decodeKey 4 [21, 288, 308, 560, 562] = some code1775 := by
  rw [← serial1775]
  exact decodeKey_serial code1775 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1764).take 12 = [[21, 288, 304, 561, 565], [21, 288, 304, 562, 564], [21, 288, 304, 563, 563], [21, 288, 305, 560, 565], [21, 288, 305, 561, 564], [21, 288, 305, 562, 563], [21, 288, 306, 560, 564], [21, 288, 306, 561, 563], [21, 288, 306, 562, 562], [21, 288, 307, 560, 563], [21, 288, 307, 561, 562], [21, 288, 308, 560, 562]] :=
  Eq.refl [[21, 288, 304, 561, 565], [21, 288, 304, 562, 564], [21, 288, 304, 563, 563], [21, 288, 305, 560, 565], [21, 288, 305, 561, 564], [21, 288, 305, 562, 563], [21, 288, 306, 560, 564], [21, 288, 306, 561, 563], [21, 288, 306, 562, 562], [21, 288, 307, 560, 563], [21, 288, 307, 561, 562], [21, 288, 308, 560, 562]]

theorem slice1764 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1764 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1764 (MostafaFinal.strict_of_compact code1764 adj1764 witness1764
    scaled1764 6 adjChecked1764.symm bfs1764 scores1764 margin1764)
  (scoresOn_cons decoded1765 (MostafaFinal.strict_of_compact code1765 adj1765 witness1765
    scaled1765 2 adjChecked1765.symm bfs1765 scores1765 margin1765)
  (scoresOn_cons decoded1766 (MostafaFinal.strict_of_compact code1766 adj1766 witness1766
    scaled1766 6 adjChecked1766.symm bfs1766 scores1766 margin1766)
  (scoresOn_cons decoded1767 (MostafaFinal.strict_of_compact code1767 adj1767 witness1767
    scaled1767 2 adjChecked1767.symm bfs1767 scores1767 margin1767)
  (scoresOn_cons decoded1768 (MostafaFinal.strict_of_compact code1768 adj1768 witness1768
    scaled1768 2 adjChecked1768.symm bfs1768 scores1768 margin1768)
  (scoresOn_cons decoded1769 (MostafaFinal.strict_of_compact code1769 adj1769 witness1769
    scaled1769 2 adjChecked1769.symm bfs1769 scores1769 margin1769)
  (scoresOn_cons decoded1770 (MostafaFinal.strict_of_compact code1770 adj1770 witness1770
    scaled1770 2 adjChecked1770.symm bfs1770 scores1770 margin1770)
  (scoresOn_cons decoded1771 (MostafaFinal.strict_of_compact code1771 adj1771 witness1771
    scaled1771 6 adjChecked1771.symm bfs1771 scores1771 margin1771)
  (scoresOn_cons decoded1772 (MostafaFinal.strict_of_compact code1772 adj1772 witness1772
    scaled1772 2 adjChecked1772.symm bfs1772 scores1772 margin1772)
  (scoresOn_cons decoded1773 (MostafaFinal.strict_of_compact code1773 adj1773 witness1773
    scaled1773 2 adjChecked1773.symm bfs1773 scores1773 margin1773)
  (scoresOn_cons decoded1774 (MostafaFinal.strict_of_compact code1774 adj1774 witness1774
    scaled1774 2 adjChecked1774.symm bfs1774 scores1774 margin1774)
  (scoresOn_cons decoded1775 (MostafaFinal.strict_of_compact code1775 adj1775 witness1775
    scaled1775 2 adjChecked1775.symm bfs1775 scores1775 margin1775)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1764N12
