/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1668N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1668 through 1679. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1668N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1668 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 5, 1, 2].get⟩

private def adj1668 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 11, 13], [2, 4], [11, 12, 14], [2, 8], [7, 9], [8, 10], [9, 12], [4, 6], [6, 10], [4, 14], [6, 13]]

private def witness1668 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (7, 1), (6, 1), (8, 2), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (7, 2), (5, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1668 : Vector Nat 15 := #v[0, 26, 88, 48, 59, 59, 35, 39, 31, 27, 25, 25, 26, 14, 8]

private theorem bfs1668 : bfsCheck 15 (adjData adj1668) (witnessData witness1668) = true := Eq.refl true

private theorem scores1668 : scoresCheck 15 2 (witnessData witness1668) scaled1668.toList = true := Eq.refl true

private theorem margin1668 : marginCheck 15 (adjData adj1668) scaled1668.toList = true := Eq.refl true

private def vertices1668 : Vector code1668.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1668.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1668.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1668.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1668.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1668.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1668.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1668.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1668.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1668.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1668.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1668.extra 4))⟩]

private def edges1668 : List (code1668.Vertex × code1668.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1668.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1668.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1668.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1668.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1668.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1668.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1668.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1668.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1668.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1668.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1668.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1668.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1668.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1668.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1668.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1668.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1668.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1668.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1668.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1668.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1668.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1668.extra 4))⟩, Sum.inl 3)]

private theorem increasing1668 : MostafaCompact.increasing (vertices1668.toList.map (vertexKey code1668)) = true := Eq.refl true

private theorem verticesChecked1668 : (letI := codeOrder code1668; vertexVector code1668.Vertex) = vertices1668 :=
  vertexVector_of_increasing code1668 vertices1668 increasing1668

private theorem edgesChecked1668 : ((orderedEdges code1668) == edges1668) = true := Eq.refl true

private theorem adjRaw1668 : ((predecessorsFrom code1668 vertices1668 edges1668).toList == adj1668.toList) = true := Eq.refl true

private theorem adjChecked1668 : (letI := codeOrder code1668; indexedPredecessors code1668.graph) = adj1668 := by
  rw [← predecessorsFrom_eq, verticesChecked1668, beq_iff_eq.mp edgesChecked1668]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1668)

private theorem serial1668 : serialCode code1668 = [18, 289, 309, 561, 562] := Eq.refl [18, 289, 309, 561, 562]

private theorem decoded1668 : decodeKey 4 [18, 289, 309, 561, 562] = some code1668 := by
  rw [← serial1668]
  exact decodeKey_serial code1668 (by decide) (by decide +kernel)

private def code1669 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 6, 0, 2].get⟩

private def adj1669 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 12], [2, 4], [4, 13, 14], [2, 8], [7, 9], [8, 10], [9, 11], [10, 14], [4, 13], [6, 12], [6, 11]]

private def witness1669 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (6, 1), (7, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (5, 1), (6, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 3), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 3), (5, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (1, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled1669 : Vector Nat 15 := #v[0, 78, 270, 144, 191, 183, 146, 123, 95, 77, 69, 72, 23, 14, 93]

private theorem bfs1669 : bfsCheck 15 (adjData adj1669) (witnessData witness1669) = true := Eq.refl true

private theorem scores1669 : scoresCheck 15 6 (witnessData witness1669) scaled1669.toList = true := Eq.refl true

private theorem margin1669 : marginCheck 15 (adjData adj1669) scaled1669.toList = true := Eq.refl true

private def vertices1669 : Vector code1669.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1669.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1669.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1669.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1669.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1669.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1669.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1669.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1669.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1669.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1669.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1669.extra 2))⟩]

private def edges1669 : List (code1669.Vertex × code1669.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1669.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1669.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1669.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1669.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1669.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1669.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1669.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1669.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1669.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1669.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1669.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1669.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1669.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1669.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1669.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1669.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1669.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1669.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1669.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1669.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1669.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1669.extra 4))⟩, Sum.inl 3)]

private theorem increasing1669 : MostafaCompact.increasing (vertices1669.toList.map (vertexKey code1669)) = true := Eq.refl true

private theorem verticesChecked1669 : (letI := codeOrder code1669; vertexVector code1669.Vertex) = vertices1669 :=
  vertexVector_of_increasing code1669 vertices1669 increasing1669

private theorem edgesChecked1669 : ((orderedEdges code1669) == edges1669) = true := Eq.refl true

private theorem adjRaw1669 : ((predecessorsFrom code1669 vertices1669 edges1669).toList == adj1669.toList) = true := Eq.refl true

private theorem adjChecked1669 : (letI := codeOrder code1669; indexedPredecessors code1669.graph) = adj1669 := by
  rw [← predecessorsFrom_eq, verticesChecked1669, beq_iff_eq.mp edgesChecked1669]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1669)

private theorem serial1669 : serialCode code1669 = [18, 289, 310, 560, 562] := Eq.refl [18, 289, 310, 560, 562]

private theorem decoded1669 : decodeKey 4 [18, 289, 310, 560, 562] = some code1669 := by
  rw [← serial1669]
  exact decodeKey_serial code1669 (by decide) (by decide +kernel)

private def code1670 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 6, 1, 1].get⟩

private def adj1670 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 11, 13], [2, 4], [11, 13, 14], [2, 8], [7, 9], [8, 10], [9, 12], [4, 6], [10, 14], [4, 6], [6, 12]]

private def witness1670 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 1), (7, 1), (6, 1), (8, 1), (6, 1), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (7, 1), (5, 1), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (3, 1), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (4, 1), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (5, 2), (2, 1), (4, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (0, 1), (5, 2), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 2), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 2), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (4, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled1670 : Vector Nat 15 := #v[0, 26, 90, 48, 53, 56, 35, 46, 38, 32, 28, 16, 24, 16, 26]

private theorem bfs1670 : bfsCheck 15 (adjData adj1670) (witnessData witness1670) = true := Eq.refl true

private theorem scores1670 : scoresCheck 15 2 (witnessData witness1670) scaled1670.toList = true := Eq.refl true

private theorem margin1670 : marginCheck 15 (adjData adj1670) scaled1670.toList = true := Eq.refl true

private def vertices1670 : Vector code1670.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1670.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1670.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1670.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1670.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1670.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1670.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1670.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1670.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1670.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1670.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1670.extra 2))⟩]

private def edges1670 : List (code1670.Vertex × code1670.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1670.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1670.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1670.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1670.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1670.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1670.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1670.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1670.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1670.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1670.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1670.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1670.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1670.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1670.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1670.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1670.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1670.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1670.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1670.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1670.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1670.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1670.extra 4))⟩, Sum.inl 3)]

private theorem increasing1670 : MostafaCompact.increasing (vertices1670.toList.map (vertexKey code1670)) = true := Eq.refl true

private theorem verticesChecked1670 : (letI := codeOrder code1670; vertexVector code1670.Vertex) = vertices1670 :=
  vertexVector_of_increasing code1670 vertices1670 increasing1670

private theorem edgesChecked1670 : ((orderedEdges code1670) == edges1670) = true := Eq.refl true

private theorem adjRaw1670 : ((predecessorsFrom code1670 vertices1670 edges1670).toList == adj1670.toList) = true := Eq.refl true

private theorem adjChecked1670 : (letI := codeOrder code1670; indexedPredecessors code1670.graph) = adj1670 := by
  rw [← predecessorsFrom_eq, verticesChecked1670, beq_iff_eq.mp edgesChecked1670]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1670)

private theorem serial1670 : serialCode code1670 = [18, 289, 310, 561, 561] := Eq.refl [18, 289, 310, 561, 561]

private theorem decoded1670 : decodeKey 4 [18, 289, 310, 561, 561] = some code1670 := by
  rw [← serial1670]
  exact decodeKey_serial code1670 (by decide) (by decide +kernel)

private def code1671 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 0, 5].get⟩

private def adj1671 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 10], [2, 7], [4, 9, 14], [4, 5], [2, 9], [6, 8], [4, 11], [10, 12], [11, 13], [12, 14], [6, 13]]

private def witness1671 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1671 : Vector Nat 15 := #v[0, 26, 72, 48, 60, 38, 60, 42, 38, 42, 30, 14, 6, 14, 30]

private theorem bfs1671 : bfsCheck 15 (adjData adj1671) (witnessData witness1671) = true := Eq.refl true

private theorem scores1671 : scoresCheck 15 2 (witnessData witness1671) scaled1671.toList = true := Eq.refl true

private theorem margin1671 : marginCheck 15 (adjData adj1671) scaled1671.toList = true := Eq.refl true

private def vertices1671 : Vector code1671.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1671.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1671.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1671.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1671.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1671.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1671.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1671.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1671.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1671.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1671.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1671.extra 4))⟩]

private def edges1671 : List (code1671.Vertex × code1671.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1671.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1671.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1671.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1671.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1671.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1671.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1671.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1671.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1671.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1671.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1671.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1671.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1671.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1671.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1671.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1671.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1671.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1671.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1671.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1671.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1671.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1671.extra 4))⟩, Sum.inl 3)]

private theorem increasing1671 : MostafaCompact.increasing (vertices1671.toList.map (vertexKey code1671)) = true := Eq.refl true

private theorem verticesChecked1671 : (letI := codeOrder code1671; vertexVector code1671.Vertex) = vertices1671 :=
  vertexVector_of_increasing code1671 vertices1671 increasing1671

private theorem edgesChecked1671 : ((orderedEdges code1671) == edges1671) = true := Eq.refl true

private theorem adjRaw1671 : ((predecessorsFrom code1671 vertices1671 edges1671).toList == adj1671.toList) = true := Eq.refl true

private theorem adjChecked1671 : (letI := codeOrder code1671; indexedPredecessors code1671.graph) = adj1671 := by
  rw [← predecessorsFrom_eq, verticesChecked1671, beq_iff_eq.mp edgesChecked1671]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1671)

private theorem serial1671 : serialCode code1671 = [18, 290, 306, 560, 565] := Eq.refl [18, 290, 306, 560, 565]

private theorem decoded1671 : decodeKey 4 [18, 290, 306, 560, 565] = some code1671 := by
  rw [← serial1671]
  exact decodeKey_serial code1671 (by decide) (by decide +kernel)

private def code1672 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 1, 4].get⟩

private def adj1672 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 10, 11], [2, 7], [9, 10, 14], [4, 5], [2, 9], [6, 8], [4, 6], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1672 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1672 : Vector Nat 15 := #v[0, 26, 77, 48, 53, 41, 53, 42, 41, 42, 19, 22, 10, 10, 22]

private theorem bfs1672 : bfsCheck 15 (adjData adj1672) (witnessData witness1672) = true := Eq.refl true

private theorem scores1672 : scoresCheck 15 2 (witnessData witness1672) scaled1672.toList = true := Eq.refl true

private theorem margin1672 : marginCheck 15 (adjData adj1672) scaled1672.toList = true := Eq.refl true

private def vertices1672 : Vector code1672.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1672.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1672.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1672.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1672.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1672.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1672.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1672.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1672.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1672.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1672.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1672.extra 4))⟩]

private def edges1672 : List (code1672.Vertex × code1672.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1672.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1672.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1672.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1672.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1672.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1672.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1672.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1672.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1672.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1672.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1672.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1672.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1672.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1672.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1672.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1672.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1672.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1672.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1672.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1672.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1672.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1672.extra 4))⟩, Sum.inl 3)]

private theorem increasing1672 : MostafaCompact.increasing (vertices1672.toList.map (vertexKey code1672)) = true := Eq.refl true

private theorem verticesChecked1672 : (letI := codeOrder code1672; vertexVector code1672.Vertex) = vertices1672 :=
  vertexVector_of_increasing code1672 vertices1672 increasing1672

private theorem edgesChecked1672 : ((orderedEdges code1672) == edges1672) = true := Eq.refl true

private theorem adjRaw1672 : ((predecessorsFrom code1672 vertices1672 edges1672).toList == adj1672.toList) = true := Eq.refl true

private theorem adjChecked1672 : (letI := codeOrder code1672; indexedPredecessors code1672.graph) = adj1672 := by
  rw [← predecessorsFrom_eq, verticesChecked1672, beq_iff_eq.mp edgesChecked1672]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1672)

private theorem serial1672 : serialCode code1672 = [18, 290, 306, 561, 564] := Eq.refl [18, 290, 306, 561, 564]

private theorem decoded1672 : decodeKey 4 [18, 290, 306, 561, 564] = some code1672 := by
  rw [← serial1672]
  exact decodeKey_serial code1672 (by decide) (by decide +kernel)

private def code1673 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 2, 3].get⟩

private def adj1673 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 10, 12], [2, 7], [9, 11, 14], [4, 5], [2, 9], [6, 8], [4, 11], [6, 10], [4, 13], [12, 14], [6, 13]]

private def witness1673 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 1), (7, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1673 : Vector Nat 15 := #v[0, 26, 80, 48, 48, 43, 48, 42, 43, 42, 14, 14, 17, 12, 17]

private theorem bfs1673 : bfsCheck 15 (adjData adj1673) (witnessData witness1673) = true := Eq.refl true

private theorem scores1673 : scoresCheck 15 2 (witnessData witness1673) scaled1673.toList = true := Eq.refl true

private theorem margin1673 : marginCheck 15 (adjData adj1673) scaled1673.toList = true := Eq.refl true

private def vertices1673 : Vector code1673.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1673.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1673.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1673.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1673.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1673.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1673.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1673.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1673.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1673.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1673.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1673.extra 4))⟩]

private def edges1673 : List (code1673.Vertex × code1673.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1673.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1673.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1673.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1673.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1673.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1673.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1673.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1673.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1673.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1673.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1673.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1673.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1673.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1673.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1673.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1673.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1673.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1673.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1673.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1673.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1673.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1673.extra 4))⟩, Sum.inl 3)]

private theorem increasing1673 : MostafaCompact.increasing (vertices1673.toList.map (vertexKey code1673)) = true := Eq.refl true

private theorem verticesChecked1673 : (letI := codeOrder code1673; vertexVector code1673.Vertex) = vertices1673 :=
  vertexVector_of_increasing code1673 vertices1673 increasing1673

private theorem edgesChecked1673 : ((orderedEdges code1673) == edges1673) = true := Eq.refl true

private theorem adjRaw1673 : ((predecessorsFrom code1673 vertices1673 edges1673).toList == adj1673.toList) = true := Eq.refl true

private theorem adjChecked1673 : (letI := codeOrder code1673; indexedPredecessors code1673.graph) = adj1673 := by
  rw [← predecessorsFrom_eq, verticesChecked1673, beq_iff_eq.mp edgesChecked1673]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1673)

private theorem serial1673 : serialCode code1673 = [18, 290, 306, 562, 563] := Eq.refl [18, 290, 306, 562, 563]

private theorem decoded1673 : decodeKey 4 [18, 290, 306, 562, 563] = some code1673 := by
  rw [← serial1673]
  exact decodeKey_serial code1673 (by decide) (by decide +kernel)

private def code1674 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 3, 0, 4].get⟩

private def adj1674 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 11], [2, 7], [4, 10, 14], [4, 5], [2, 9], [8, 10], [6, 9], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1674 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 2), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 3), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 2), (3, 1), (6, 3), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 3), (8, 3), (6, 3), (7, 3), (3, 2), (5, 2), (2, 1), (4, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1674 : Vector Nat 15 := #v[0, 78, 230, 144, 200, 153, 164, 159, 92, 93, 99, 72, 26, 20, 60]

private theorem bfs1674 : bfsCheck 15 (adjData adj1674) (witnessData witness1674) = true := Eq.refl true

private theorem scores1674 : scoresCheck 15 6 (witnessData witness1674) scaled1674.toList = true := Eq.refl true

private theorem margin1674 : marginCheck 15 (adjData adj1674) scaled1674.toList = true := Eq.refl true

private def vertices1674 : Vector code1674.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1674.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1674.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1674.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1674.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1674.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1674.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1674.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1674.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1674.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1674.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1674.extra 4))⟩]

private def edges1674 : List (code1674.Vertex × code1674.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1674.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1674.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1674.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1674.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1674.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1674.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1674.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1674.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1674.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1674.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1674.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1674.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1674.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1674.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1674.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1674.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1674.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1674.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1674.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1674.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1674.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1674.extra 4))⟩, Sum.inl 3)]

private theorem increasing1674 : MostafaCompact.increasing (vertices1674.toList.map (vertexKey code1674)) = true := Eq.refl true

private theorem verticesChecked1674 : (letI := codeOrder code1674; vertexVector code1674.Vertex) = vertices1674 :=
  vertexVector_of_increasing code1674 vertices1674 increasing1674

private theorem edgesChecked1674 : ((orderedEdges code1674) == edges1674) = true := Eq.refl true

private theorem adjRaw1674 : ((predecessorsFrom code1674 vertices1674 edges1674).toList == adj1674.toList) = true := Eq.refl true

private theorem adjChecked1674 : (letI := codeOrder code1674; indexedPredecessors code1674.graph) = adj1674 := by
  rw [← predecessorsFrom_eq, verticesChecked1674, beq_iff_eq.mp edgesChecked1674]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1674)

private theorem serial1674 : serialCode code1674 = [18, 290, 307, 560, 564] := Eq.refl [18, 290, 307, 560, 564]

private theorem decoded1674 : decodeKey 4 [18, 290, 307, 560, 564] = some code1674 := by
  rw [← serial1674]
  exact decodeKey_serial code1674 (by decide) (by decide +kernel)

private def code1675 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 3, 1, 3].get⟩

private def adj1675 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 11, 12], [2, 7], [10, 11, 14], [4, 5], [2, 9], [8, 10], [6, 9], [4, 6], [4, 13], [12, 14], [6, 13]]

private def witness1675 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 1), (5, 2), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 2), (5, 2), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1675 : Vector Nat 15 := #v[0, 26, 80, 48, 54, 48, 42, 48, 38, 36, 36, 18, 18, 8, 12]

private theorem bfs1675 : bfsCheck 15 (adjData adj1675) (witnessData witness1675) = true := Eq.refl true

private theorem scores1675 : scoresCheck 15 2 (witnessData witness1675) scaled1675.toList = true := Eq.refl true

private theorem margin1675 : marginCheck 15 (adjData adj1675) scaled1675.toList = true := Eq.refl true

private def vertices1675 : Vector code1675.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1675.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1675.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1675.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1675.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1675.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1675.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1675.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1675.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1675.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1675.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1675.extra 4))⟩]

private def edges1675 : List (code1675.Vertex × code1675.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1675.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1675.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1675.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1675.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1675.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1675.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1675.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1675.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1675.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1675.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1675.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1675.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1675.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1675.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1675.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1675.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1675.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1675.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1675.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1675.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1675.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1675.extra 4))⟩, Sum.inl 3)]

private theorem increasing1675 : MostafaCompact.increasing (vertices1675.toList.map (vertexKey code1675)) = true := Eq.refl true

private theorem verticesChecked1675 : (letI := codeOrder code1675; vertexVector code1675.Vertex) = vertices1675 :=
  vertexVector_of_increasing code1675 vertices1675 increasing1675

private theorem edgesChecked1675 : ((orderedEdges code1675) == edges1675) = true := Eq.refl true

private theorem adjRaw1675 : ((predecessorsFrom code1675 vertices1675 edges1675).toList == adj1675.toList) = true := Eq.refl true

private theorem adjChecked1675 : (letI := codeOrder code1675; indexedPredecessors code1675.graph) = adj1675 := by
  rw [← predecessorsFrom_eq, verticesChecked1675, beq_iff_eq.mp edgesChecked1675]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1675)

private theorem serial1675 : serialCode code1675 = [18, 290, 307, 561, 563] := Eq.refl [18, 290, 307, 561, 563]

private theorem decoded1675 : decodeKey 4 [18, 290, 307, 561, 563] = some code1675 := by
  rw [← serial1675]
  exact decodeKey_serial code1675 (by decide) (by decide +kernel)

private def code1676 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 3, 2, 2].get⟩

private def adj1676 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 11, 13], [2, 7], [10, 12, 14], [4, 5], [2, 9], [8, 10], [6, 9], [4, 12], [6, 11], [4, 14], [6, 13]]

private def witness1676 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 1), (5, 3), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (5, 3), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 2), (5, 3), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (4, 2), (0, 1), (3, 1), (4, 1), (5, 3), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 3), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (4, 1), (1, 1), (5, 3), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1676 : Vector Nat 15 := #v[0, 78, 246, 144, 152, 148, 116, 144, 120, 112, 108, 48, 39, 48, 39]

private theorem bfs1676 : bfsCheck 15 (adjData adj1676) (witnessData witness1676) = true := Eq.refl true

private theorem scores1676 : scoresCheck 15 6 (witnessData witness1676) scaled1676.toList = true := Eq.refl true

private theorem margin1676 : marginCheck 15 (adjData adj1676) scaled1676.toList = true := Eq.refl true

private def vertices1676 : Vector code1676.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1676.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1676.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1676.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1676.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1676.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1676.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1676.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1676.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1676.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1676.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1676.extra 4))⟩]

private def edges1676 : List (code1676.Vertex × code1676.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1676.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1676.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1676.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1676.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1676.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1676.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1676.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1676.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1676.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1676.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1676.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1676.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1676.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1676.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1676.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1676.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1676.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1676.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1676.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1676.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1676.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1676.extra 4))⟩, Sum.inl 3)]

private theorem increasing1676 : MostafaCompact.increasing (vertices1676.toList.map (vertexKey code1676)) = true := Eq.refl true

private theorem verticesChecked1676 : (letI := codeOrder code1676; vertexVector code1676.Vertex) = vertices1676 :=
  vertexVector_of_increasing code1676 vertices1676 increasing1676

private theorem edgesChecked1676 : ((orderedEdges code1676) == edges1676) = true := Eq.refl true

private theorem adjRaw1676 : ((predecessorsFrom code1676 vertices1676 edges1676).toList == adj1676.toList) = true := Eq.refl true

private theorem adjChecked1676 : (letI := codeOrder code1676; indexedPredecessors code1676.graph) = adj1676 := by
  rw [← predecessorsFrom_eq, verticesChecked1676, beq_iff_eq.mp edgesChecked1676]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1676)

private theorem serial1676 : serialCode code1676 = [18, 290, 307, 562, 562] := Eq.refl [18, 290, 307, 562, 562]

private theorem decoded1676 : decodeKey 4 [18, 290, 307, 562, 562] = some code1676 := by
  rw [← serial1676]
  exact decodeKey_serial code1676 (by decide) (by decide +kernel)

private def code1677 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 4, 0, 3].get⟩

private def adj1677 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 12], [2, 7], [4, 11, 14], [4, 5], [2, 9], [8, 10], [9, 11], [6, 10], [4, 13], [12, 14], [6, 13]]

private def witness1677 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (2, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1677 : Vector Nat 15 := #v[0, 26, 81, 48, 65, 57, 47, 57, 30, 27, 27, 27, 15, 2, 9]

private theorem bfs1677 : bfsCheck 15 (adjData adj1677) (witnessData witness1677) = true := Eq.refl true

private theorem scores1677 : scoresCheck 15 2 (witnessData witness1677) scaled1677.toList = true := Eq.refl true

private theorem margin1677 : marginCheck 15 (adjData adj1677) scaled1677.toList = true := Eq.refl true

private def vertices1677 : Vector code1677.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1677.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1677.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1677.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1677.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1677.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1677.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1677.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1677.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1677.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1677.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1677.extra 4))⟩]

private def edges1677 : List (code1677.Vertex × code1677.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1677.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1677.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1677.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1677.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1677.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1677.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1677.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1677.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1677.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1677.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1677.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1677.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1677.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1677.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1677.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1677.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1677.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1677.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1677.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1677.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1677.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1677.extra 4))⟩, Sum.inl 3)]

private theorem increasing1677 : MostafaCompact.increasing (vertices1677.toList.map (vertexKey code1677)) = true := Eq.refl true

private theorem verticesChecked1677 : (letI := codeOrder code1677; vertexVector code1677.Vertex) = vertices1677 :=
  vertexVector_of_increasing code1677 vertices1677 increasing1677

private theorem edgesChecked1677 : ((orderedEdges code1677) == edges1677) = true := Eq.refl true

private theorem adjRaw1677 : ((predecessorsFrom code1677 vertices1677 edges1677).toList == adj1677.toList) = true := Eq.refl true

private theorem adjChecked1677 : (letI := codeOrder code1677; indexedPredecessors code1677.graph) = adj1677 := by
  rw [← predecessorsFrom_eq, verticesChecked1677, beq_iff_eq.mp edgesChecked1677]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1677)

private theorem serial1677 : serialCode code1677 = [18, 290, 308, 560, 563] := Eq.refl [18, 290, 308, 560, 563]

private theorem decoded1677 : decodeKey 4 [18, 290, 308, 560, 563] = some code1677 := by
  rw [← serial1677]
  exact decodeKey_serial code1677 (by decide) (by decide +kernel)

private def code1678 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 4, 1, 2].get⟩

private def adj1678 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 12, 13], [2, 7], [11, 12, 14], [4, 5], [2, 9], [8, 10], [9, 11], [6, 10], [4, 6], [4, 14], [6, 13]]

private def witness1678 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (8, 2), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1678 : Vector Nat 15 := #v[0, 26, 84, 48, 53, 55, 32, 53, 37, 33, 31, 29, 19, 14, 8]

private theorem bfs1678 : bfsCheck 15 (adjData adj1678) (witnessData witness1678) = true := Eq.refl true

private theorem scores1678 : scoresCheck 15 2 (witnessData witness1678) scaled1678.toList = true := Eq.refl true

private theorem margin1678 : marginCheck 15 (adjData adj1678) scaled1678.toList = true := Eq.refl true

private def vertices1678 : Vector code1678.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1678.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1678.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1678.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1678.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1678.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1678.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1678.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1678.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1678.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1678.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1678.extra 4))⟩]

private def edges1678 : List (code1678.Vertex × code1678.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1678.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1678.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1678.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1678.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1678.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1678.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1678.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1678.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1678.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1678.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1678.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1678.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1678.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1678.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1678.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1678.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1678.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1678.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1678.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1678.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1678.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1678.extra 4))⟩, Sum.inl 3)]

private theorem increasing1678 : MostafaCompact.increasing (vertices1678.toList.map (vertexKey code1678)) = true := Eq.refl true

private theorem verticesChecked1678 : (letI := codeOrder code1678; vertexVector code1678.Vertex) = vertices1678 :=
  vertexVector_of_increasing code1678 vertices1678 increasing1678

private theorem edgesChecked1678 : ((orderedEdges code1678) == edges1678) = true := Eq.refl true

private theorem adjRaw1678 : ((predecessorsFrom code1678 vertices1678 edges1678).toList == adj1678.toList) = true := Eq.refl true

private theorem adjChecked1678 : (letI := codeOrder code1678; indexedPredecessors code1678.graph) = adj1678 := by
  rw [← predecessorsFrom_eq, verticesChecked1678, beq_iff_eq.mp edgesChecked1678]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1678)

private theorem serial1678 : serialCode code1678 = [18, 290, 308, 561, 562] := Eq.refl [18, 290, 308, 561, 562]

private theorem decoded1678 : decodeKey 4 [18, 290, 308, 561, 562] = some code1678 := by
  rw [← serial1678]
  exact decodeKey_serial code1678 (by decide) (by decide +kernel)

private def code1679 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 5, 0, 2].get⟩

private def adj1679 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 13], [2, 7], [4, 12, 14], [4, 5], [2, 9], [8, 10], [9, 11], [10, 12], [6, 11], [4, 14], [6, 13]]

private def witness1679 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 3), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (6, 3), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (4, 2), (1, 1), (3, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1679 : Vector Nat 15 := #v[0, 78, 258, 144, 173, 171, 128, 165, 113, 95, 87, 81, 84, 23, 14]

private theorem bfs1679 : bfsCheck 15 (adjData adj1679) (witnessData witness1679) = true := Eq.refl true

private theorem scores1679 : scoresCheck 15 6 (witnessData witness1679) scaled1679.toList = true := Eq.refl true

private theorem margin1679 : marginCheck 15 (adjData adj1679) scaled1679.toList = true := Eq.refl true

private def vertices1679 : Vector code1679.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1679.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1679.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1679.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1679.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1679.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1679.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1679.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1679.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1679.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1679.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1679.extra 4))⟩]

private def edges1679 : List (code1679.Vertex × code1679.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1679.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1679.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1679.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1679.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1679.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1679.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1679.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1679.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1679.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1679.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1679.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1679.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1679.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1679.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1679.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1679.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1679.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1679.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1679.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1679.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1679.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1679.extra 4))⟩, Sum.inl 3)]

private theorem increasing1679 : MostafaCompact.increasing (vertices1679.toList.map (vertexKey code1679)) = true := Eq.refl true

private theorem verticesChecked1679 : (letI := codeOrder code1679; vertexVector code1679.Vertex) = vertices1679 :=
  vertexVector_of_increasing code1679 vertices1679 increasing1679

private theorem edgesChecked1679 : ((orderedEdges code1679) == edges1679) = true := Eq.refl true

private theorem adjRaw1679 : ((predecessorsFrom code1679 vertices1679 edges1679).toList == adj1679.toList) = true := Eq.refl true

private theorem adjChecked1679 : (letI := codeOrder code1679; indexedPredecessors code1679.graph) = adj1679 := by
  rw [← predecessorsFrom_eq, verticesChecked1679, beq_iff_eq.mp edgesChecked1679]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1679)

private theorem serial1679 : serialCode code1679 = [18, 290, 309, 560, 562] := Eq.refl [18, 290, 309, 560, 562]

private theorem decoded1679 : decodeKey 4 [18, 290, 309, 560, 562] = some code1679 := by
  rw [← serial1679]
  exact decodeKey_serial code1679 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1668).take 12 = [[18, 289, 309, 561, 562], [18, 289, 310, 560, 562], [18, 289, 310, 561, 561], [18, 290, 306, 560, 565], [18, 290, 306, 561, 564], [18, 290, 306, 562, 563], [18, 290, 307, 560, 564], [18, 290, 307, 561, 563], [18, 290, 307, 562, 562], [18, 290, 308, 560, 563], [18, 290, 308, 561, 562], [18, 290, 309, 560, 562]] :=
  Eq.refl [[18, 289, 309, 561, 562], [18, 289, 310, 560, 562], [18, 289, 310, 561, 561], [18, 290, 306, 560, 565], [18, 290, 306, 561, 564], [18, 290, 306, 562, 563], [18, 290, 307, 560, 564], [18, 290, 307, 561, 563], [18, 290, 307, 562, 562], [18, 290, 308, 560, 563], [18, 290, 308, 561, 562], [18, 290, 309, 560, 562]]

theorem slice1668 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1668 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1668 (MostafaFinal.strict_of_compact code1668 adj1668 witness1668
    scaled1668 2 adjChecked1668.symm bfs1668 scores1668 margin1668)
  (scoresOn_cons decoded1669 (MostafaFinal.strict_of_compact code1669 adj1669 witness1669
    scaled1669 6 adjChecked1669.symm bfs1669 scores1669 margin1669)
  (scoresOn_cons decoded1670 (MostafaFinal.strict_of_compact code1670 adj1670 witness1670
    scaled1670 2 adjChecked1670.symm bfs1670 scores1670 margin1670)
  (scoresOn_cons decoded1671 (MostafaFinal.strict_of_compact code1671 adj1671 witness1671
    scaled1671 2 adjChecked1671.symm bfs1671 scores1671 margin1671)
  (scoresOn_cons decoded1672 (MostafaFinal.strict_of_compact code1672 adj1672 witness1672
    scaled1672 2 adjChecked1672.symm bfs1672 scores1672 margin1672)
  (scoresOn_cons decoded1673 (MostafaFinal.strict_of_compact code1673 adj1673 witness1673
    scaled1673 2 adjChecked1673.symm bfs1673 scores1673 margin1673)
  (scoresOn_cons decoded1674 (MostafaFinal.strict_of_compact code1674 adj1674 witness1674
    scaled1674 6 adjChecked1674.symm bfs1674 scores1674 margin1674)
  (scoresOn_cons decoded1675 (MostafaFinal.strict_of_compact code1675 adj1675 witness1675
    scaled1675 2 adjChecked1675.symm bfs1675 scores1675 margin1675)
  (scoresOn_cons decoded1676 (MostafaFinal.strict_of_compact code1676 adj1676 witness1676
    scaled1676 6 adjChecked1676.symm bfs1676 scores1676 margin1676)
  (scoresOn_cons decoded1677 (MostafaFinal.strict_of_compact code1677 adj1677 witness1677
    scaled1677 2 adjChecked1677.symm bfs1677 scores1677 margin1677)
  (scoresOn_cons decoded1678 (MostafaFinal.strict_of_compact code1678 adj1678 witness1678
    scaled1678 2 adjChecked1678.symm bfs1678 scores1678 margin1678)
  (scoresOn_cons decoded1679 (MostafaFinal.strict_of_compact code1679 adj1679 witness1679
    scaled1679 6 adjChecked1679.symm bfs1679 scores1679 margin1679)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1668N12
