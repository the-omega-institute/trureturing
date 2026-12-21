/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1272N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1272 through 1283. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1272N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1272 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 3, 3].get⟩

private def adj1272 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 11], [7, 10, 13], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [4, 9], [3, 12], [11, 13], [4, 12]]

private def witness1272 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1272 : Vector Nat 14 := #v[0, 24, 62, 57, 33, 26, 22, 22, 23, 17, 15, 23, 17, 15]

private theorem bfs1272 : bfsCheck 14 (adjData adj1272) (witnessData witness1272) = true := Eq.refl true

private theorem scores1272 : scoresCheck 14 2 (witnessData witness1272) scaled1272.toList = true := Eq.refl true

private theorem margin1272 : marginCheck 14 (adjData adj1272) scaled1272.toList = true := Eq.refl true

private def vertices1272 : Vector code1272.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1272.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1272.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1272.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1272.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1272.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1272.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1272.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1272.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1272.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1272.extra 4))⟩]

private def edges1272 : List (code1272.Vertex × code1272.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1272.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1272.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1272.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1272.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1272.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1272.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1272.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1272.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1272.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1272.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1272.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1272.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1272.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1272.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1272.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1272.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1272.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1272.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1272.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1272.extra 4))⟩, Sum.inl 3)]

private theorem increasing1272 : MostafaCompact.increasing (vertices1272.toList.map (vertexKey code1272)) = true := Eq.refl true

private theorem verticesChecked1272 : (letI := codeOrder code1272; vertexVector code1272.Vertex) = vertices1272 :=
  vertexVector_of_increasing code1272 vertices1272 increasing1272

private theorem edgesChecked1272 : ((orderedEdges code1272) == edges1272) = true := Eq.refl true

private theorem adjRaw1272 : ((predecessorsFrom code1272 vertices1272 edges1272).toList == adj1272.toList) = true := Eq.refl true

private theorem adjChecked1272 : (letI := codeOrder code1272; indexedPredecessors code1272.graph) = adj1272 := by
  rw [← predecessorsFrom_eq, verticesChecked1272, beq_iff_eq.mp edgesChecked1272]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1272)

private theorem serial1272 : serialCode code1272 = [17, 288, 307, 563, 563] := Eq.refl [17, 288, 307, 563, 563]

private theorem decoded1272 : decodeKey 4 [17, 288, 307, 563, 563] = some code1272 := by
  rw [← serial1272]
  exact decodeKey_serial code1272 (by decide) (by decide +kernel)

private def code1273 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 0, 5].get⟩

private def adj1273 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 8, 13], [2, 6], [5, 7], [6, 8], [4, 7], [3, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1273 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1273 : Vector Nat 14 := #v[0, 24, 65, 73, 57, 19, 10, 11, 21, 29, 15, 6, 11, 25]

private theorem bfs1273 : bfsCheck 14 (adjData adj1273) (witnessData witness1273) = true := Eq.refl true

private theorem scores1273 : scoresCheck 14 2 (witnessData witness1273) scaled1273.toList = true := Eq.refl true

private theorem margin1273 : marginCheck 14 (adjData adj1273) scaled1273.toList = true := Eq.refl true

private def vertices1273 : Vector code1273.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1273.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1273.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1273.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1273.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1273.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1273.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1273.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1273.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1273.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1273.extra 4))⟩]

private def edges1273 : List (code1273.Vertex × code1273.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1273.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1273.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1273.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1273.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1273.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1273.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1273.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1273.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1273.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1273.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1273.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1273.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1273.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1273.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1273.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1273.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1273.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1273.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1273.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1273.extra 4))⟩, Sum.inl 3)]

private theorem increasing1273 : MostafaCompact.increasing (vertices1273.toList.map (vertexKey code1273)) = true := Eq.refl true

private theorem verticesChecked1273 : (letI := codeOrder code1273; vertexVector code1273.Vertex) = vertices1273 :=
  vertexVector_of_increasing code1273 vertices1273 increasing1273

private theorem edgesChecked1273 : ((orderedEdges code1273) == edges1273) = true := Eq.refl true

private theorem adjRaw1273 : ((predecessorsFrom code1273 vertices1273 edges1273).toList == adj1273.toList) = true := Eq.refl true

private theorem adjChecked1273 : (letI := codeOrder code1273; indexedPredecessors code1273.graph) = adj1273 := by
  rw [← predecessorsFrom_eq, verticesChecked1273, beq_iff_eq.mp edgesChecked1273]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1273)

private theorem serial1273 : serialCode code1273 = [17, 288, 308, 560, 565] := Eq.refl [17, 288, 308, 560, 565]

private theorem decoded1273 : decodeKey 4 [17, 288, 308, 560, 565] = some code1273 := by
  rw [← serial1273]
  exact decodeKey_serial code1273 (by decide) (by decide +kernel)

private def code1274 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 1, 4].get⟩

private def adj1274 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 10], [8, 9, 13], [2, 6], [5, 7], [6, 8], [4, 7], [3, 4], [3, 11], [10, 12], [11, 13], [4, 12]]

private def witness1274 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1274 : Vector Nat 14 := #v[0, 24, 65, 64, 44, 24, 17, 16, 21, 29, 24, 14, 10, 16]

private theorem bfs1274 : bfsCheck 14 (adjData adj1274) (witnessData witness1274) = true := Eq.refl true

private theorem scores1274 : scoresCheck 14 2 (witnessData witness1274) scaled1274.toList = true := Eq.refl true

private theorem margin1274 : marginCheck 14 (adjData adj1274) scaled1274.toList = true := Eq.refl true

private def vertices1274 : Vector code1274.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1274.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1274.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1274.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1274.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1274.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1274.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1274.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1274.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1274.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1274.extra 4))⟩]

private def edges1274 : List (code1274.Vertex × code1274.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1274.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1274.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1274.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1274.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1274.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1274.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1274.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1274.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1274.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1274.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1274.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1274.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1274.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1274.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1274.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1274.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1274.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1274.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1274.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1274.extra 4))⟩, Sum.inl 3)]

private theorem increasing1274 : MostafaCompact.increasing (vertices1274.toList.map (vertexKey code1274)) = true := Eq.refl true

private theorem verticesChecked1274 : (letI := codeOrder code1274; vertexVector code1274.Vertex) = vertices1274 :=
  vertexVector_of_increasing code1274 vertices1274 increasing1274

private theorem edgesChecked1274 : ((orderedEdges code1274) == edges1274) = true := Eq.refl true

private theorem adjRaw1274 : ((predecessorsFrom code1274 vertices1274 edges1274).toList == adj1274.toList) = true := Eq.refl true

private theorem adjChecked1274 : (letI := codeOrder code1274; indexedPredecessors code1274.graph) = adj1274 := by
  rw [← predecessorsFrom_eq, verticesChecked1274, beq_iff_eq.mp edgesChecked1274]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1274)

private theorem serial1274 : serialCode code1274 = [17, 288, 308, 561, 564] := Eq.refl [17, 288, 308, 561, 564]

private theorem decoded1274 : decodeKey 4 [17, 288, 308, 561, 564] = some code1274 := by
  rw [← serial1274]
  exact decodeKey_serial code1274 (by decide) (by decide +kernel)

private def code1275 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 2, 3].get⟩

private def adj1275 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [8, 10, 13], [2, 6], [5, 7], [6, 8], [4, 7], [3, 10], [4, 9], [3, 12], [11, 13], [4, 12]]

private def witness1275 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1275 : Vector Nat 14 := #v[0, 24, 65, 57, 33, 28, 22, 20, 21, 22, 18, 22, 16, 14]

private theorem bfs1275 : bfsCheck 14 (adjData adj1275) (witnessData witness1275) = true := Eq.refl true

private theorem scores1275 : scoresCheck 14 2 (witnessData witness1275) scaled1275.toList = true := Eq.refl true

private theorem margin1275 : marginCheck 14 (adjData adj1275) scaled1275.toList = true := Eq.refl true

private def vertices1275 : Vector code1275.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1275.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1275.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1275.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1275.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1275.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1275.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1275.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1275.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1275.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1275.extra 4))⟩]

private def edges1275 : List (code1275.Vertex × code1275.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1275.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1275.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1275.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1275.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1275.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1275.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1275.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1275.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1275.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1275.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1275.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1275.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1275.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1275.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1275.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1275.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1275.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1275.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1275.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1275.extra 4))⟩, Sum.inl 3)]

private theorem increasing1275 : MostafaCompact.increasing (vertices1275.toList.map (vertexKey code1275)) = true := Eq.refl true

private theorem verticesChecked1275 : (letI := codeOrder code1275; vertexVector code1275.Vertex) = vertices1275 :=
  vertexVector_of_increasing code1275 vertices1275 increasing1275

private theorem edgesChecked1275 : ((orderedEdges code1275) == edges1275) = true := Eq.refl true

private theorem adjRaw1275 : ((predecessorsFrom code1275 vertices1275 edges1275).toList == adj1275.toList) = true := Eq.refl true

private theorem adjChecked1275 : (letI := codeOrder code1275; indexedPredecessors code1275.graph) = adj1275 := by
  rw [← predecessorsFrom_eq, verticesChecked1275, beq_iff_eq.mp edgesChecked1275]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1275)

private theorem serial1275 : serialCode code1275 = [17, 288, 308, 562, 563] := Eq.refl [17, 288, 308, 562, 563]

private theorem decoded1275 : decodeKey 4 [17, 288, 308, 562, 563] = some code1275 := by
  rw [← serial1275]
  exact decodeKey_serial code1275 (by decide) (by decide +kernel)

private def code1276 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 0, 4].get⟩

private def adj1276 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 9, 13], [2, 6], [5, 7], [6, 8], [7, 9], [4, 8], [3, 11], [10, 12], [11, 13], [4, 12]]

private def witness1276 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1276 : Vector Nat 14 := #v[0, 72, 207, 212, 170, 81, 50, 38, 51, 81, 66, 26, 20, 54]

private theorem bfs1276 : bfsCheck 14 (adjData adj1276) (witnessData witness1276) = true := Eq.refl true

private theorem scores1276 : scoresCheck 14 6 (witnessData witness1276) scaled1276.toList = true := Eq.refl true

private theorem margin1276 : marginCheck 14 (adjData adj1276) scaled1276.toList = true := Eq.refl true

private def vertices1276 : Vector code1276.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1276.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1276.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1276.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1276.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1276.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1276.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1276.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1276.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1276.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1276.extra 4))⟩]

private def edges1276 : List (code1276.Vertex × code1276.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1276.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1276.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1276.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1276.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1276.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1276.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1276.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1276.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1276.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1276.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1276.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1276.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1276.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1276.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1276.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1276.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1276.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1276.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1276.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1276.extra 4))⟩, Sum.inl 3)]

private theorem increasing1276 : MostafaCompact.increasing (vertices1276.toList.map (vertexKey code1276)) = true := Eq.refl true

private theorem verticesChecked1276 : (letI := codeOrder code1276; vertexVector code1276.Vertex) = vertices1276 :=
  vertexVector_of_increasing code1276 vertices1276 increasing1276

private theorem edgesChecked1276 : ((orderedEdges code1276) == edges1276) = true := Eq.refl true

private theorem adjRaw1276 : ((predecessorsFrom code1276 vertices1276 edges1276).toList == adj1276.toList) = true := Eq.refl true

private theorem adjChecked1276 : (letI := codeOrder code1276; indexedPredecessors code1276.graph) = adj1276 := by
  rw [← predecessorsFrom_eq, verticesChecked1276, beq_iff_eq.mp edgesChecked1276]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1276)

private theorem serial1276 : serialCode code1276 = [17, 288, 309, 560, 564] := Eq.refl [17, 288, 309, 560, 564]

private theorem decoded1276 : decodeKey 4 [17, 288, 309, 560, 564] = some code1276 := by
  rw [← serial1276]
  exact decodeKey_serial code1276 (by decide) (by decide +kernel)

private def code1277 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 1, 3].get⟩

private def adj1277 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [9, 10, 13], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [4, 8], [3, 12], [11, 13], [4, 12]]

private def witness1277 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1277 : Vector Nat 14 := #v[0, 24, 68, 60, 42, 30, 22, 18, 18, 28, 24, 18, 10, 12]

private theorem bfs1277 : bfsCheck 14 (adjData adj1277) (witnessData witness1277) = true := Eq.refl true

private theorem scores1277 : scoresCheck 14 2 (witnessData witness1277) scaled1277.toList = true := Eq.refl true

private theorem margin1277 : marginCheck 14 (adjData adj1277) scaled1277.toList = true := Eq.refl true

private def vertices1277 : Vector code1277.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1277.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1277.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1277.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1277.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1277.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1277.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1277.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1277.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1277.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1277.extra 4))⟩]

private def edges1277 : List (code1277.Vertex × code1277.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1277.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1277.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1277.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1277.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1277.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1277.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1277.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1277.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1277.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1277.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1277.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1277.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1277.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1277.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1277.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1277.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1277.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1277.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1277.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1277.extra 4))⟩, Sum.inl 3)]

private theorem increasing1277 : MostafaCompact.increasing (vertices1277.toList.map (vertexKey code1277)) = true := Eq.refl true

private theorem verticesChecked1277 : (letI := codeOrder code1277; vertexVector code1277.Vertex) = vertices1277 :=
  vertexVector_of_increasing code1277 vertices1277 increasing1277

private theorem edgesChecked1277 : ((orderedEdges code1277) == edges1277) = true := Eq.refl true

private theorem adjRaw1277 : ((predecessorsFrom code1277 vertices1277 edges1277).toList == adj1277.toList) = true := Eq.refl true

private theorem adjChecked1277 : (letI := codeOrder code1277; indexedPredecessors code1277.graph) = adj1277 := by
  rw [← predecessorsFrom_eq, verticesChecked1277, beq_iff_eq.mp edgesChecked1277]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1277)

private theorem serial1277 : serialCode code1277 = [17, 288, 309, 561, 563] := Eq.refl [17, 288, 309, 561, 563]

private theorem decoded1277 : decodeKey 4 [17, 288, 309, 561, 563] = some code1277 := by
  rw [← serial1277]
  exact decodeKey_serial code1277 (by decide) (by decide +kernel)

private def code1278 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 2, 2].get⟩

private def adj1278 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 12], [10, 11, 13], [2, 6], [5, 7], [6, 8], [7, 11], [3, 10], [4, 9], [4, 8], [3, 13], [4, 12]]

private def witness1278 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (7, 3), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (6, 3), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (5, 3), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 3), (1, 1), (2, 1), (4, 2), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (0, 1), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 3), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 3), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 3), (6, 3), (5, 3), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1278 : Vector Nat 14 := #v[0, 72, 204, 166, 106, 98, 76, 64, 62, 61, 49, 72, 61, 49]

private theorem bfs1278 : bfsCheck 14 (adjData adj1278) (witnessData witness1278) = true := Eq.refl true

private theorem scores1278 : scoresCheck 14 6 (witnessData witness1278) scaled1278.toList = true := Eq.refl true

private theorem margin1278 : marginCheck 14 (adjData adj1278) scaled1278.toList = true := Eq.refl true

private def vertices1278 : Vector code1278.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1278.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1278.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1278.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1278.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1278.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1278.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1278.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1278.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1278.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1278.extra 4))⟩]

private def edges1278 : List (code1278.Vertex × code1278.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1278.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1278.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1278.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1278.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1278.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1278.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1278.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1278.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1278.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1278.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1278.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1278.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1278.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1278.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1278.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1278.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1278.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1278.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1278.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1278.extra 4))⟩, Sum.inl 3)]

private theorem increasing1278 : MostafaCompact.increasing (vertices1278.toList.map (vertexKey code1278)) = true := Eq.refl true

private theorem verticesChecked1278 : (letI := codeOrder code1278; vertexVector code1278.Vertex) = vertices1278 :=
  vertexVector_of_increasing code1278 vertices1278 increasing1278

private theorem edgesChecked1278 : ((orderedEdges code1278) == edges1278) = true := Eq.refl true

private theorem adjRaw1278 : ((predecessorsFrom code1278 vertices1278 edges1278).toList == adj1278.toList) = true := Eq.refl true

private theorem adjChecked1278 : (letI := codeOrder code1278; indexedPredecessors code1278.graph) = adj1278 := by
  rw [← predecessorsFrom_eq, verticesChecked1278, beq_iff_eq.mp edgesChecked1278]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1278)

private theorem serial1278 : serialCode code1278 = [17, 288, 309, 562, 562] := Eq.refl [17, 288, 309, 562, 562]

private theorem decoded1278 : decodeKey 4 [17, 288, 309, 562, 562] = some code1278 := by
  rw [← serial1278]
  exact decodeKey_serial code1278 (by decide) (by decide +kernel)

private def code1279 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 6, 0, 3].get⟩

private def adj1279 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 12, 13], [2, 6], [5, 7], [6, 8], [7, 9], [8, 13], [3, 11], [10, 12], [4, 11], [4, 9]]

private def witness1279 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1279 : Vector Nat 14 := #v[0, 24, 71, 65, 53, 33, 23, 16, 15, 21, 13, 2, 9, 31]

private theorem bfs1279 : bfsCheck 14 (adjData adj1279) (witnessData witness1279) = true := Eq.refl true

private theorem scores1279 : scoresCheck 14 2 (witnessData witness1279) scaled1279.toList = true := Eq.refl true

private theorem margin1279 : marginCheck 14 (adjData adj1279) scaled1279.toList = true := Eq.refl true

private def vertices1279 : Vector code1279.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1279.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1279.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1279.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1279.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1279.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1279.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1279.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1279.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1279.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1279.extra 2))⟩]

private def edges1279 : List (code1279.Vertex × code1279.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1279.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1279.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1279.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1279.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1279.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1279.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1279.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1279.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1279.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1279.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1279.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1279.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1279.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1279.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1279.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1279.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1279.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1279.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1279.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1279.extra 4))⟩, Sum.inl 3)]

private theorem increasing1279 : MostafaCompact.increasing (vertices1279.toList.map (vertexKey code1279)) = true := Eq.refl true

private theorem verticesChecked1279 : (letI := codeOrder code1279; vertexVector code1279.Vertex) = vertices1279 :=
  vertexVector_of_increasing code1279 vertices1279 increasing1279

private theorem edgesChecked1279 : ((orderedEdges code1279) == edges1279) = true := Eq.refl true

private theorem adjRaw1279 : ((predecessorsFrom code1279 vertices1279 edges1279).toList == adj1279.toList) = true := Eq.refl true

private theorem adjChecked1279 : (letI := codeOrder code1279; indexedPredecessors code1279.graph) = adj1279 := by
  rw [← predecessorsFrom_eq, verticesChecked1279, beq_iff_eq.mp edgesChecked1279]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1279)

private theorem serial1279 : serialCode code1279 = [17, 288, 310, 560, 563] := Eq.refl [17, 288, 310, 560, 563]

private theorem decoded1279 : decodeKey 4 [17, 288, 310, 560, 563] = some code1279 := by
  rw [← serial1279]
  exact decodeKey_serial code1279 (by decide) (by decide +kernel)

private def code1280 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 6, 1, 2].get⟩

private def adj1280 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [9, 12, 13], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [8, 13], [3, 12], [4, 11], [4, 10]]

private def witness1280 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1280 : Vector Nat 14 := #v[0, 24, 70, 54, 38, 36, 28, 22, 20, 26, 22, 12, 8, 28]

private theorem bfs1280 : bfsCheck 14 (adjData adj1280) (witnessData witness1280) = true := Eq.refl true

private theorem scores1280 : scoresCheck 14 2 (witnessData witness1280) scaled1280.toList = true := Eq.refl true

private theorem margin1280 : marginCheck 14 (adjData adj1280) scaled1280.toList = true := Eq.refl true

private def vertices1280 : Vector code1280.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1280.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1280.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1280.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1280.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1280.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1280.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1280.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1280.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1280.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1280.extra 2))⟩]

private def edges1280 : List (code1280.Vertex × code1280.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1280.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1280.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1280.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1280.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1280.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1280.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1280.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1280.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1280.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1280.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1280.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1280.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1280.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1280.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1280.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1280.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1280.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1280.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1280.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1280.extra 4))⟩, Sum.inl 3)]

private theorem increasing1280 : MostafaCompact.increasing (vertices1280.toList.map (vertexKey code1280)) = true := Eq.refl true

private theorem verticesChecked1280 : (letI := codeOrder code1280; vertexVector code1280.Vertex) = vertices1280 :=
  vertexVector_of_increasing code1280 vertices1280 increasing1280

private theorem edgesChecked1280 : ((orderedEdges code1280) == edges1280) = true := Eq.refl true

private theorem adjRaw1280 : ((predecessorsFrom code1280 vertices1280 edges1280).toList == adj1280.toList) = true := Eq.refl true

private theorem adjChecked1280 : (letI := codeOrder code1280; indexedPredecessors code1280.graph) = adj1280 := by
  rw [← predecessorsFrom_eq, verticesChecked1280, beq_iff_eq.mp edgesChecked1280]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1280)

private theorem serial1280 : serialCode code1280 = [17, 288, 310, 561, 562] := Eq.refl [17, 288, 310, 561, 562]

private theorem decoded1280 : decodeKey 4 [17, 288, 310, 561, 562] = some code1280 := by
  rw [← serial1280]
  exact decodeKey_serial code1280 (by decide) (by decide +kernel)

private def code1281 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 7, 0, 2].get⟩

private def adj1281 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 11, 13], [2, 6], [5, 7], [6, 8], [7, 9], [8, 12], [3, 11], [4, 10], [9, 13], [4, 12]]

private def witness1281 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (4, 1), (5, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (3, 1), (4, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 3), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 3), (5, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (0, 1), (1, 1), (4, 2), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1281 : Vector Nat 14 := #v[0, 72, 216, 176, 146, 114, 90, 68, 56, 60, 20, 14, 78, 102]

private theorem bfs1281 : bfsCheck 14 (adjData adj1281) (witnessData witness1281) = true := Eq.refl true

private theorem scores1281 : scoresCheck 14 6 (witnessData witness1281) scaled1281.toList = true := Eq.refl true

private theorem margin1281 : marginCheck 14 (adjData adj1281) scaled1281.toList = true := Eq.refl true

private def vertices1281 : Vector code1281.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1281.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1281.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1281.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1281.extra 2))⟩]

private def edges1281 : List (code1281.Vertex × code1281.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1281.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1281.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1281.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1281.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1281.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1281.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1281.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1281.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1281.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1281.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1281.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1281.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1281.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1281.extra 4))⟩, Sum.inl 3)]

private theorem increasing1281 : MostafaCompact.increasing (vertices1281.toList.map (vertexKey code1281)) = true := Eq.refl true

private theorem verticesChecked1281 : (letI := codeOrder code1281; vertexVector code1281.Vertex) = vertices1281 :=
  vertexVector_of_increasing code1281 vertices1281 increasing1281

private theorem edgesChecked1281 : ((orderedEdges code1281) == edges1281) = true := Eq.refl true

private theorem adjRaw1281 : ((predecessorsFrom code1281 vertices1281 edges1281).toList == adj1281.toList) = true := Eq.refl true

private theorem adjChecked1281 : (letI := codeOrder code1281; indexedPredecessors code1281.graph) = adj1281 := by
  rw [← predecessorsFrom_eq, verticesChecked1281, beq_iff_eq.mp edgesChecked1281]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1281)

private theorem serial1281 : serialCode code1281 = [17, 288, 311, 560, 562] := Eq.refl [17, 288, 311, 560, 562]

private theorem decoded1281 : decodeKey 4 [17, 288, 311, 560, 562] = some code1281 := by
  rw [← serial1281]
  exact decodeKey_serial code1281 (by decide) (by decide +kernel)

private def code1282 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 7, 1, 1].get⟩

private def adj1282 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [9, 11, 13], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [8, 12], [3, 4], [10, 13], [4, 12]]

private def witness1282 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (7, 1), (4, 1), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 1), (3, 1), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 1), (2, 1), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 2), (1, 1), (4, 2), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (4, 2), (5, 2), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1282 : Vector Nat 14 := #v[0, 24, 70, 49, 37, 40, 34, 28, 24, 16, 22, 16, 24, 30]

private theorem bfs1282 : bfsCheck 14 (adjData adj1282) (witnessData witness1282) = true := Eq.refl true

private theorem scores1282 : scoresCheck 14 2 (witnessData witness1282) scaled1282.toList = true := Eq.refl true

private theorem margin1282 : marginCheck 14 (adjData adj1282) scaled1282.toList = true := Eq.refl true

private def vertices1282 : Vector code1282.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1282.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1282.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1282.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1282.extra 2))⟩]

private def edges1282 : List (code1282.Vertex × code1282.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1282.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1282.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1282.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1282.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1282.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1282.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1282.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1282.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1282.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1282.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1282.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1282.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1282.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1282.extra 4))⟩, Sum.inl 3)]

private theorem increasing1282 : MostafaCompact.increasing (vertices1282.toList.map (vertexKey code1282)) = true := Eq.refl true

private theorem verticesChecked1282 : (letI := codeOrder code1282; vertexVector code1282.Vertex) = vertices1282 :=
  vertexVector_of_increasing code1282 vertices1282 increasing1282

private theorem edgesChecked1282 : ((orderedEdges code1282) == edges1282) = true := Eq.refl true

private theorem adjRaw1282 : ((predecessorsFrom code1282 vertices1282 edges1282).toList == adj1282.toList) = true := Eq.refl true

private theorem adjChecked1282 : (letI := codeOrder code1282; indexedPredecessors code1282.graph) = adj1282 := by
  rw [← predecessorsFrom_eq, verticesChecked1282, beq_iff_eq.mp edgesChecked1282]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1282)

private theorem serial1282 : serialCode code1282 = [17, 288, 311, 561, 561] := Eq.refl [17, 288, 311, 561, 561]

private theorem decoded1282 : decodeKey 4 [17, 288, 311, 561, 561] = some code1282 := by
  rw [← serial1282]
  exact decodeKey_serial code1282 (by decide) (by decide +kernel)

private def code1283 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 0, 7].get⟩

private def adj1283 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 6, 13], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1283 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1283 : Vector Nat 14 := #v[0, 24, 46, 55, 27, 55, 27, 37, 27, 17, 12, 17, 27, 37]

private theorem bfs1283 : bfsCheck 14 (adjData adj1283) (witnessData witness1283) = true := Eq.refl true

private theorem scores1283 : scoresCheck 14 2 (witnessData witness1283) scaled1283.toList = true := Eq.refl true

private theorem margin1283 : marginCheck 14 (adjData adj1283) scaled1283.toList = true := Eq.refl true

private def vertices1283 : Vector code1283.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1283.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1283.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1283.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1283.extra 4))⟩]

private def edges1283 : List (code1283.Vertex × code1283.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1283.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1283.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1283.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1283.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1283.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1283.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1283.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1283.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1283.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1283.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1283.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1283.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1283.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1283.extra 4))⟩, Sum.inl 3)]

private theorem increasing1283 : MostafaCompact.increasing (vertices1283.toList.map (vertexKey code1283)) = true := Eq.refl true

private theorem verticesChecked1283 : (letI := codeOrder code1283; vertexVector code1283.Vertex) = vertices1283 :=
  vertexVector_of_increasing code1283 vertices1283 increasing1283

private theorem edgesChecked1283 : ((orderedEdges code1283) == edges1283) = true := Eq.refl true

private theorem adjRaw1283 : ((predecessorsFrom code1283 vertices1283 edges1283).toList == adj1283.toList) = true := Eq.refl true

private theorem adjChecked1283 : (letI := codeOrder code1283; indexedPredecessors code1283.graph) = adj1283 := by
  rw [← predecessorsFrom_eq, verticesChecked1283, beq_iff_eq.mp edgesChecked1283]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1283)

private theorem serial1283 : serialCode code1283 = [17, 289, 305, 560, 567] := Eq.refl [17, 289, 305, 560, 567]

private theorem decoded1283 : decodeKey 4 [17, 289, 305, 560, 567] = some code1283 := by
  rw [← serial1283]
  exact decodeKey_serial code1283 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1272).take 12 = [[17, 288, 307, 563, 563], [17, 288, 308, 560, 565], [17, 288, 308, 561, 564], [17, 288, 308, 562, 563], [17, 288, 309, 560, 564], [17, 288, 309, 561, 563], [17, 288, 309, 562, 562], [17, 288, 310, 560, 563], [17, 288, 310, 561, 562], [17, 288, 311, 560, 562], [17, 288, 311, 561, 561], [17, 289, 305, 560, 567]] :=
  Eq.refl [[17, 288, 307, 563, 563], [17, 288, 308, 560, 565], [17, 288, 308, 561, 564], [17, 288, 308, 562, 563], [17, 288, 309, 560, 564], [17, 288, 309, 561, 563], [17, 288, 309, 562, 562], [17, 288, 310, 560, 563], [17, 288, 310, 561, 562], [17, 288, 311, 560, 562], [17, 288, 311, 561, 561], [17, 289, 305, 560, 567]]

theorem slice1272 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1272 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1272 (MostafaFinal.strict_of_compact code1272 adj1272 witness1272
    scaled1272 2 adjChecked1272.symm bfs1272 scores1272 margin1272)
  (scoresOn_cons decoded1273 (MostafaFinal.strict_of_compact code1273 adj1273 witness1273
    scaled1273 2 adjChecked1273.symm bfs1273 scores1273 margin1273)
  (scoresOn_cons decoded1274 (MostafaFinal.strict_of_compact code1274 adj1274 witness1274
    scaled1274 2 adjChecked1274.symm bfs1274 scores1274 margin1274)
  (scoresOn_cons decoded1275 (MostafaFinal.strict_of_compact code1275 adj1275 witness1275
    scaled1275 2 adjChecked1275.symm bfs1275 scores1275 margin1275)
  (scoresOn_cons decoded1276 (MostafaFinal.strict_of_compact code1276 adj1276 witness1276
    scaled1276 6 adjChecked1276.symm bfs1276 scores1276 margin1276)
  (scoresOn_cons decoded1277 (MostafaFinal.strict_of_compact code1277 adj1277 witness1277
    scaled1277 2 adjChecked1277.symm bfs1277 scores1277 margin1277)
  (scoresOn_cons decoded1278 (MostafaFinal.strict_of_compact code1278 adj1278 witness1278
    scaled1278 6 adjChecked1278.symm bfs1278 scores1278 margin1278)
  (scoresOn_cons decoded1279 (MostafaFinal.strict_of_compact code1279 adj1279 witness1279
    scaled1279 2 adjChecked1279.symm bfs1279 scores1279 margin1279)
  (scoresOn_cons decoded1280 (MostafaFinal.strict_of_compact code1280 adj1280 witness1280
    scaled1280 2 adjChecked1280.symm bfs1280 scores1280 margin1280)
  (scoresOn_cons decoded1281 (MostafaFinal.strict_of_compact code1281 adj1281 witness1281
    scaled1281 6 adjChecked1281.symm bfs1281 scores1281 margin1281)
  (scoresOn_cons decoded1282 (MostafaFinal.strict_of_compact code1282 adj1282 witness1282
    scaled1282 2 adjChecked1282.symm bfs1282 scores1282 margin1282)
  (scoresOn_cons decoded1283 (MostafaFinal.strict_of_compact code1283 adj1283 witness1283
    scaled1283 2 adjChecked1283.symm bfs1283 scores1283 margin1283)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1272N12
