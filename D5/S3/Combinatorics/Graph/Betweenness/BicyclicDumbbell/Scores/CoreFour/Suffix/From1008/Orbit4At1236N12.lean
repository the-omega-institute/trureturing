/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1236N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1236 through 1247. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1236N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1236 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 0, 5].get⟩

private def adj1236 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 8, 13], [2, 3], [1, 7], [6, 8], [4, 7], [2, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1236 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1236 : Vector Nat 14 := #v[0, 35, 64, 32, 59, 40, 18, 24, 32, 28, 14, 6, 12, 26]

private theorem bfs1236 : bfsCheck 14 (adjData adj1236) (witnessData witness1236) = true := Eq.refl true

private theorem scores1236 : scoresCheck 14 2 (witnessData witness1236) scaled1236.toList = true := Eq.refl true

private theorem margin1236 : marginCheck 14 (adjData adj1236) scaled1236.toList = true := Eq.refl true

private def vertices1236 : Vector code1236.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1236.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1236.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1236.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1236.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1236.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1236.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1236.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1236.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1236.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1236.extra 4))⟩]

private def edges1236 : List (code1236.Vertex × code1236.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1236.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1236.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1236.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1236.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1236.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1236.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1236.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1236.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1236.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1236.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1236.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1236.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1236.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1236.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1236.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1236.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1236.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1236.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1236.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1236.extra 4))⟩, Sum.inl 3)]

private theorem increasing1236 : MostafaCompact.increasing (vertices1236.toList.map (vertexKey code1236)) = true := Eq.refl true

private theorem verticesChecked1236 : (letI := codeOrder code1236; vertexVector code1236.Vertex) = vertices1236 :=
  vertexVector_of_increasing code1236 vertices1236 increasing1236

private theorem edgesChecked1236 : ((orderedEdges code1236) == edges1236) = true := Eq.refl true

private theorem adjRaw1236 : ((predecessorsFrom code1236 vertices1236 edges1236).toList == adj1236.toList) = true := Eq.refl true

private theorem adjChecked1236 : (letI := codeOrder code1236; indexedPredecessors code1236.graph) = adj1236 := by
  rw [← predecessorsFrom_eq, verticesChecked1236, beq_iff_eq.mp edgesChecked1236]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1236)

private theorem serial1236 : serialCode code1236 = [16, 290, 307, 560, 565] := Eq.refl [16, 290, 307, 560, 565]

private theorem decoded1236 : decodeKey 4 [16, 290, 307, 560, 565] = some code1236 := by
  rw [← serial1236]
  exact decodeKey_serial code1236 (by decide) (by decide +kernel)

private def code1237 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 1, 4].get⟩

private def adj1237 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 9, 10], [1, 5], [8, 9, 13], [2, 3], [1, 7], [6, 8], [4, 7], [2, 4], [2, 11], [10, 12], [11, 13], [4, 12]]

private def witness1237 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1237 : Vector Nat 14 := #v[0, 39, 53, 31, 49, 37, 24, 27, 33, 24, 21, 12, 11, 19]

private theorem bfs1237 : bfsCheck 14 (adjData adj1237) (witnessData witness1237) = true := Eq.refl true

private theorem scores1237 : scoresCheck 14 2 (witnessData witness1237) scaled1237.toList = true := Eq.refl true

private theorem margin1237 : marginCheck 14 (adjData adj1237) scaled1237.toList = true := Eq.refl true

private def vertices1237 : Vector code1237.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1237.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1237.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1237.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1237.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1237.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1237.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1237.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1237.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1237.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1237.extra 4))⟩]

private def edges1237 : List (code1237.Vertex × code1237.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1237.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1237.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1237.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1237.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1237.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1237.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1237.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1237.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1237.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1237.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1237.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1237.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1237.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1237.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1237.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1237.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1237.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1237.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1237.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1237.extra 4))⟩, Sum.inl 3)]

private theorem increasing1237 : MostafaCompact.increasing (vertices1237.toList.map (vertexKey code1237)) = true := Eq.refl true

private theorem verticesChecked1237 : (letI := codeOrder code1237; vertexVector code1237.Vertex) = vertices1237 :=
  vertexVector_of_increasing code1237 vertices1237 increasing1237

private theorem edgesChecked1237 : ((orderedEdges code1237) == edges1237) = true := Eq.refl true

private theorem adjRaw1237 : ((predecessorsFrom code1237 vertices1237 edges1237).toList == adj1237.toList) = true := Eq.refl true

private theorem adjChecked1237 : (letI := codeOrder code1237; indexedPredecessors code1237.graph) = adj1237 := by
  rw [← predecessorsFrom_eq, verticesChecked1237, beq_iff_eq.mp edgesChecked1237]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1237)

private theorem serial1237 : serialCode code1237 = [16, 290, 307, 561, 564] := Eq.refl [16, 290, 307, 561, 564]

private theorem decoded1237 : decodeKey 4 [16, 290, 307, 561, 564] = some code1237 := by
  rw [← serial1237]
  exact decodeKey_serial code1237 (by decide) (by decide +kernel)

private def code1238 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 2, 3].get⟩

private def adj1238 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 9, 11], [1, 5], [8, 10, 13], [2, 3], [1, 7], [6, 8], [4, 7], [2, 10], [4, 9], [2, 12], [11, 13], [4, 12]]

private def witness1238 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (5, 2), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1238 : Vector Nat 14 := #v[0, 42, 47, 33, 43, 37, 27, 29, 33, 19, 18, 18, 14, 16]

private theorem bfs1238 : bfsCheck 14 (adjData adj1238) (witnessData witness1238) = true := Eq.refl true

private theorem scores1238 : scoresCheck 14 2 (witnessData witness1238) scaled1238.toList = true := Eq.refl true

private theorem margin1238 : marginCheck 14 (adjData adj1238) scaled1238.toList = true := Eq.refl true

private def vertices1238 : Vector code1238.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1238.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1238.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1238.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1238.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1238.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1238.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1238.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1238.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1238.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1238.extra 4))⟩]

private def edges1238 : List (code1238.Vertex × code1238.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1238.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1238.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1238.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1238.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1238.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1238.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1238.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1238.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1238.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1238.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1238.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1238.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1238.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1238.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1238.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1238.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1238.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1238.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1238.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1238.extra 4))⟩, Sum.inl 3)]

private theorem increasing1238 : MostafaCompact.increasing (vertices1238.toList.map (vertexKey code1238)) = true := Eq.refl true

private theorem verticesChecked1238 : (letI := codeOrder code1238; vertexVector code1238.Vertex) = vertices1238 :=
  vertexVector_of_increasing code1238 vertices1238 increasing1238

private theorem edgesChecked1238 : ((orderedEdges code1238) == edges1238) = true := Eq.refl true

private theorem adjRaw1238 : ((predecessorsFrom code1238 vertices1238 edges1238).toList == adj1238.toList) = true := Eq.refl true

private theorem adjChecked1238 : (letI := codeOrder code1238; indexedPredecessors code1238.graph) = adj1238 := by
  rw [← predecessorsFrom_eq, verticesChecked1238, beq_iff_eq.mp edgesChecked1238]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1238)

private theorem serial1238 : serialCode code1238 = [16, 290, 307, 562, 563] := Eq.refl [16, 290, 307, 562, 563]

private theorem decoded1238 : decodeKey 4 [16, 290, 307, 562, 563] = some code1238 := by
  rw [← serial1238]
  exact decodeKey_serial code1238 (by decide) (by decide +kernel)

private def code1239 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 0, 4].get⟩

private def adj1239 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [4, 5, 10], [1, 5], [2, 9, 13], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 11], [10, 12], [11, 13], [4, 12]]

private def witness1239 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (6, 1), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (4, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1239 : Vector Nat 14 := #v[0, 40, 63, 38, 56, 44, 18, 20, 26, 32, 21, 8, 7, 19]

private theorem bfs1239 : bfsCheck 14 (adjData adj1239) (witnessData witness1239) = true := Eq.refl true

private theorem scores1239 : scoresCheck 14 2 (witnessData witness1239) scaled1239.toList = true := Eq.refl true

private theorem margin1239 : marginCheck 14 (adjData adj1239) scaled1239.toList = true := Eq.refl true

private def vertices1239 : Vector code1239.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1239.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1239.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1239.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1239.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1239.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1239.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1239.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1239.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1239.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1239.extra 4))⟩]

private def edges1239 : List (code1239.Vertex × code1239.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1239.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1239.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1239.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1239.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1239.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1239.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1239.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1239.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1239.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1239.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1239.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1239.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1239.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1239.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1239.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1239.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1239.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1239.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1239.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1239.extra 4))⟩, Sum.inl 3)]

private theorem increasing1239 : MostafaCompact.increasing (vertices1239.toList.map (vertexKey code1239)) = true := Eq.refl true

private theorem verticesChecked1239 : (letI := codeOrder code1239; vertexVector code1239.Vertex) = vertices1239 :=
  vertexVector_of_increasing code1239 vertices1239 increasing1239

private theorem edgesChecked1239 : ((orderedEdges code1239) == edges1239) = true := Eq.refl true

private theorem adjRaw1239 : ((predecessorsFrom code1239 vertices1239 edges1239).toList == adj1239.toList) = true := Eq.refl true

private theorem adjChecked1239 : (letI := codeOrder code1239; indexedPredecessors code1239.graph) = adj1239 := by
  rw [← predecessorsFrom_eq, verticesChecked1239, beq_iff_eq.mp edgesChecked1239]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1239)

private theorem serial1239 : serialCode code1239 = [16, 290, 308, 560, 564] := Eq.refl [16, 290, 308, 560, 564]

private theorem decoded1239 : decodeKey 4 [16, 290, 308, 560, 564] = some code1239 := by
  rw [← serial1239]
  exact decodeKey_serial code1239 (by decide) (by decide +kernel)

private def code1240 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 1, 3].get⟩

private def adj1240 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 10, 11], [1, 5], [9, 10, 13], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 4], [2, 12], [11, 13], [4, 12]]

private def witness1240 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 3), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 1), (6, 3), (5, 2), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (3, 2), (5, 2), (1, 1), (4, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1240 : Vector Nat 14 := #v[0, 131, 156, 112, 135, 124, 75, 76, 86, 98, 75, 49, 30, 41]

private theorem bfs1240 : bfsCheck 14 (adjData adj1240) (witnessData witness1240) = true := Eq.refl true

private theorem scores1240 : scoresCheck 14 6 (witnessData witness1240) scaled1240.toList = true := Eq.refl true

private theorem margin1240 : marginCheck 14 (adjData adj1240) scaled1240.toList = true := Eq.refl true

private def vertices1240 : Vector code1240.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1240.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1240.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1240.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1240.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1240.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1240.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1240.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1240.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1240.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1240.extra 4))⟩]

private def edges1240 : List (code1240.Vertex × code1240.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1240.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1240.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1240.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1240.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1240.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1240.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1240.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1240.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1240.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1240.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1240.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1240.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1240.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1240.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1240.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1240.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1240.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1240.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1240.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1240.extra 4))⟩, Sum.inl 3)]

private theorem increasing1240 : MostafaCompact.increasing (vertices1240.toList.map (vertexKey code1240)) = true := Eq.refl true

private theorem verticesChecked1240 : (letI := codeOrder code1240; vertexVector code1240.Vertex) = vertices1240 :=
  vertexVector_of_increasing code1240 vertices1240 increasing1240

private theorem edgesChecked1240 : ((orderedEdges code1240) == edges1240) = true := Eq.refl true

private theorem adjRaw1240 : ((predecessorsFrom code1240 vertices1240 edges1240).toList == adj1240.toList) = true := Eq.refl true

private theorem adjChecked1240 : (letI := codeOrder code1240; indexedPredecessors code1240.graph) = adj1240 := by
  rw [← predecessorsFrom_eq, verticesChecked1240, beq_iff_eq.mp edgesChecked1240]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1240)

private theorem serial1240 : serialCode code1240 = [16, 290, 308, 561, 563] := Eq.refl [16, 290, 308, 561, 563]

private theorem decoded1240 : decodeKey 4 [16, 290, 308, 561, 563] = some code1240 := by
  rw [← serial1240]
  exact decodeKey_serial code1240 (by decide) (by decide +kernel)

private def code1241 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 2, 2].get⟩

private def adj1241 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 10, 12], [1, 5], [9, 11, 13], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 11], [4, 10], [2, 13], [4, 12]]

private def witness1241 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 1), (5, 1), (5, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 2), (5, 2), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (0, 1), (3, 1), (4, 1), (5, 1), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 1), (1, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1241 : Vector Nat 14 := #v[0, 46, 46, 38, 38, 40, 28, 28, 30, 32, 17, 15, 17, 15]

private theorem bfs1241 : bfsCheck 14 (adjData adj1241) (witnessData witness1241) = true := Eq.refl true

private theorem scores1241 : scoresCheck 14 2 (witnessData witness1241) scaled1241.toList = true := Eq.refl true

private theorem margin1241 : marginCheck 14 (adjData adj1241) scaled1241.toList = true := Eq.refl true

private def vertices1241 : Vector code1241.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1241.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1241.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1241.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1241.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1241.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1241.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1241.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1241.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1241.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1241.extra 4))⟩]

private def edges1241 : List (code1241.Vertex × code1241.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1241.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1241.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1241.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1241.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1241.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1241.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1241.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1241.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1241.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1241.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1241.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1241.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1241.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1241.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1241.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1241.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1241.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1241.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1241.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1241.extra 4))⟩, Sum.inl 3)]

private theorem increasing1241 : MostafaCompact.increasing (vertices1241.toList.map (vertexKey code1241)) = true := Eq.refl true

private theorem verticesChecked1241 : (letI := codeOrder code1241; vertexVector code1241.Vertex) = vertices1241 :=
  vertexVector_of_increasing code1241 vertices1241 increasing1241

private theorem edgesChecked1241 : ((orderedEdges code1241) == edges1241) = true := Eq.refl true

private theorem adjRaw1241 : ((predecessorsFrom code1241 vertices1241 edges1241).toList == adj1241.toList) = true := Eq.refl true

private theorem adjChecked1241 : (letI := codeOrder code1241; indexedPredecessors code1241.graph) = adj1241 := by
  rw [← predecessorsFrom_eq, verticesChecked1241, beq_iff_eq.mp edgesChecked1241]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1241)

private theorem serial1241 : serialCode code1241 = [16, 290, 308, 562, 562] := Eq.refl [16, 290, 308, 562, 562]

private theorem decoded1241 : decodeKey 4 [16, 290, 308, 562, 562] = some code1241 := by
  rw [← serial1241]
  exact decodeKey_serial code1241 (by decide) (by decide +kernel)

private def code1242 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 5, 0, 3].get⟩

private def adj1242 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [4, 5, 11], [1, 5], [2, 10, 13], [2, 3], [1, 7], [6, 8], [7, 9], [8, 10], [4, 9], [2, 12], [11, 13], [4, 12]]

private def witness1242 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1242 : Vector Nat 14 := #v[0, 46, 58, 41, 52, 45, 24, 22, 25, 29, 34, 12, 2, 10]

private theorem bfs1242 : bfsCheck 14 (adjData adj1242) (witnessData witness1242) = true := Eq.refl true

private theorem scores1242 : scoresCheck 14 2 (witnessData witness1242) scaled1242.toList = true := Eq.refl true

private theorem margin1242 : marginCheck 14 (adjData adj1242) scaled1242.toList = true := Eq.refl true

private def vertices1242 : Vector code1242.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1242.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1242.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1242.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1242.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1242.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1242.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1242.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1242.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1242.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1242.extra 4))⟩]

private def edges1242 : List (code1242.Vertex × code1242.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1242.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1242.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1242.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1242.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1242.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1242.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1242.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1242.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1242.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1242.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1242.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1242.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1242.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1242.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1242.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1242.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1242.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1242.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1242.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1242.extra 4))⟩, Sum.inl 3)]

private theorem increasing1242 : MostafaCompact.increasing (vertices1242.toList.map (vertexKey code1242)) = true := Eq.refl true

private theorem verticesChecked1242 : (letI := codeOrder code1242; vertexVector code1242.Vertex) = vertices1242 :=
  vertexVector_of_increasing code1242 vertices1242 increasing1242

private theorem edgesChecked1242 : ((orderedEdges code1242) == edges1242) = true := Eq.refl true

private theorem adjRaw1242 : ((predecessorsFrom code1242 vertices1242 edges1242).toList == adj1242.toList) = true := Eq.refl true

private theorem adjChecked1242 : (letI := codeOrder code1242; indexedPredecessors code1242.graph) = adj1242 := by
  rw [← predecessorsFrom_eq, verticesChecked1242, beq_iff_eq.mp edgesChecked1242]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1242)

private theorem serial1242 : serialCode code1242 = [16, 290, 309, 560, 563] := Eq.refl [16, 290, 309, 560, 563]

private theorem decoded1242 : decodeKey 4 [16, 290, 309, 560, 563] = some code1242 := by
  rw [← serial1242]
  exact decodeKey_serial code1242 (by decide) (by decide +kernel)

private def code1243 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 5, 1, 2].get⟩

private def adj1243 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 10, 12], [1, 5], [10, 11, 13], [2, 3], [1, 7], [6, 8], [7, 9], [8, 11], [2, 4], [4, 9], [2, 13], [4, 12]]

private def witness1243 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1243 : Vector Nat 14 := #v[0, 48, 46, 40, 38, 42, 29, 27, 28, 30, 22, 32, 11, 9]

private theorem bfs1243 : bfsCheck 14 (adjData adj1243) (witnessData witness1243) = true := Eq.refl true

private theorem scores1243 : scoresCheck 14 2 (witnessData witness1243) scaled1243.toList = true := Eq.refl true

private theorem margin1243 : marginCheck 14 (adjData adj1243) scaled1243.toList = true := Eq.refl true

private def vertices1243 : Vector code1243.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1243.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1243.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1243.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1243.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1243.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1243.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1243.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1243.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1243.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1243.extra 4))⟩]

private def edges1243 : List (code1243.Vertex × code1243.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1243.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1243.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1243.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1243.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1243.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1243.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1243.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1243.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1243.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1243.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1243.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1243.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1243.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1243.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1243.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1243.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1243.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1243.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1243.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1243.extra 4))⟩, Sum.inl 3)]

private theorem increasing1243 : MostafaCompact.increasing (vertices1243.toList.map (vertexKey code1243)) = true := Eq.refl true

private theorem verticesChecked1243 : (letI := codeOrder code1243; vertexVector code1243.Vertex) = vertices1243 :=
  vertexVector_of_increasing code1243 vertices1243 increasing1243

private theorem edgesChecked1243 : ((orderedEdges code1243) == edges1243) = true := Eq.refl true

private theorem adjRaw1243 : ((predecessorsFrom code1243 vertices1243 edges1243).toList == adj1243.toList) = true := Eq.refl true

private theorem adjChecked1243 : (letI := codeOrder code1243; indexedPredecessors code1243.graph) = adj1243 := by
  rw [← predecessorsFrom_eq, verticesChecked1243, beq_iff_eq.mp edgesChecked1243]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1243)

private theorem serial1243 : serialCode code1243 = [16, 290, 309, 561, 562] := Eq.refl [16, 290, 309, 561, 562]

private theorem decoded1243 : decodeKey 4 [16, 290, 309, 561, 562] = some code1243 := by
  rw [← serial1243]
  exact decodeKey_serial code1243 (by decide) (by decide +kernel)

private def code1244 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 6, 0, 2].get⟩

private def adj1244 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [4, 5, 11], [1, 5], [2, 12, 13], [2, 3], [1, 7], [6, 8], [7, 9], [8, 10], [9, 13], [2, 12], [4, 11], [4, 10]]

private def witness1244 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (6, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (6, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled1244 : Vector Nat 14 := #v[0, 50, 51, 42, 46, 44, 30, 26, 26, 28, 30, 6, 5, 34]

private theorem bfs1244 : bfsCheck 14 (adjData adj1244) (witnessData witness1244) = true := Eq.refl true

private theorem scores1244 : scoresCheck 14 2 (witnessData witness1244) scaled1244.toList = true := Eq.refl true

private theorem margin1244 : marginCheck 14 (adjData adj1244) scaled1244.toList = true := Eq.refl true

private def vertices1244 : Vector code1244.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1244.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1244.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1244.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1244.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1244.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1244.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1244.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1244.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1244.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1244.extra 2))⟩]

private def edges1244 : List (code1244.Vertex × code1244.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1244.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1244.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1244.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1244.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1244.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1244.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1244.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1244.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1244.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1244.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1244.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1244.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1244.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1244.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1244.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1244.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1244.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1244.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1244.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1244.extra 4))⟩, Sum.inl 3)]

private theorem increasing1244 : MostafaCompact.increasing (vertices1244.toList.map (vertexKey code1244)) = true := Eq.refl true

private theorem verticesChecked1244 : (letI := codeOrder code1244; vertexVector code1244.Vertex) = vertices1244 :=
  vertexVector_of_increasing code1244 vertices1244 increasing1244

private theorem edgesChecked1244 : ((orderedEdges code1244) == edges1244) = true := Eq.refl true

private theorem adjRaw1244 : ((predecessorsFrom code1244 vertices1244 edges1244).toList == adj1244.toList) = true := Eq.refl true

private theorem adjChecked1244 : (letI := codeOrder code1244; indexedPredecessors code1244.graph) = adj1244 := by
  rw [← predecessorsFrom_eq, verticesChecked1244, beq_iff_eq.mp edgesChecked1244]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1244)

private theorem serial1244 : serialCode code1244 = [16, 290, 310, 560, 562] := Eq.refl [16, 290, 310, 560, 562]

private theorem decoded1244 : decodeKey 4 [16, 290, 310, 560, 562] = some code1244 := by
  rw [← serial1244]
  exact decodeKey_serial code1244 (by decide) (by decide +kernel)

private def code1245 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 6, 1, 1].get⟩

private def adj1245 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 10, 12], [1, 5], [10, 12, 13], [2, 3], [1, 7], [6, 8], [7, 9], [8, 11], [2, 4], [9, 13], [2, 4], [4, 11]]

private def witness1245 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (7, 3)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (6, 3)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 3), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 3), (3, 1), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (3, 2), (6, 3), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (5, 1), (6, 3), (2, 1), (5, 2), (2, 1), (4, 2)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (6, 3), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (3, 1), (6, 2), (4, 1)], #v[(4, 1), (3, 1), (6, 3), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (5, 1), (3, 1), (6, 3), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 2), (6, 3), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(7, 3), (6, 3), (3, 2), (5, 2), (1, 1), (4, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled1245 : Vector Nat 14 := #v[0, 154, 131, 124, 113, 126, 100, 90, 88, 90, 45, 92, 45, 98]

private theorem bfs1245 : bfsCheck 14 (adjData adj1245) (witnessData witness1245) = true := Eq.refl true

private theorem scores1245 : scoresCheck 14 6 (witnessData witness1245) scaled1245.toList = true := Eq.refl true

private theorem margin1245 : marginCheck 14 (adjData adj1245) scaled1245.toList = true := Eq.refl true

private def vertices1245 : Vector code1245.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1245.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1245.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1245.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1245.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1245.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1245.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1245.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1245.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1245.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1245.extra 2))⟩]

private def edges1245 : List (code1245.Vertex × code1245.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1245.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1245.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1245.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1245.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1245.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1245.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1245.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1245.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1245.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1245.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1245.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1245.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1245.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1245.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1245.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1245.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1245.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1245.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1245.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1245.extra 4))⟩, Sum.inl 3)]

private theorem increasing1245 : MostafaCompact.increasing (vertices1245.toList.map (vertexKey code1245)) = true := Eq.refl true

private theorem verticesChecked1245 : (letI := codeOrder code1245; vertexVector code1245.Vertex) = vertices1245 :=
  vertexVector_of_increasing code1245 vertices1245 increasing1245

private theorem edgesChecked1245 : ((orderedEdges code1245) == edges1245) = true := Eq.refl true

private theorem adjRaw1245 : ((predecessorsFrom code1245 vertices1245 edges1245).toList == adj1245.toList) = true := Eq.refl true

private theorem adjChecked1245 : (letI := codeOrder code1245; indexedPredecessors code1245.graph) = adj1245 := by
  rw [← predecessorsFrom_eq, verticesChecked1245, beq_iff_eq.mp edgesChecked1245]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1245)

private theorem serial1245 : serialCode code1245 = [16, 290, 310, 561, 561] := Eq.refl [16, 290, 310, 561, 561]

private theorem decoded1245 : decodeKey 4 [16, 290, 310, 561, 561] = some code1245 := by
  rw [← serial1245]
  exact decodeKey_serial code1245 (by decide) (by decide +kernel)

private def code1246 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 0, 4].get⟩

private def adj1246 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 7], [4, 6, 10], [1, 5], [2, 9, 13], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 11], [10, 12], [11, 13], [4, 12]]

private def witness1246 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (4, 1), (3, 1), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 2), (6, 2), (2, 1), (5, 2), (4, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1246 : Vector Nat 14 := #v[0, 36, 57, 26, 57, 32, 38, 26, 32, 38, 20, 7, 7, 20]

private theorem bfs1246 : bfsCheck 14 (adjData adj1246) (witnessData witness1246) = true := Eq.refl true

private theorem scores1246 : scoresCheck 14 2 (witnessData witness1246) scaled1246.toList = true := Eq.refl true

private theorem margin1246 : marginCheck 14 (adjData adj1246) scaled1246.toList = true := Eq.refl true

private def vertices1246 : Vector code1246.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1246.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1246.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1246.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1246.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1246.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1246.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1246.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1246.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1246.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1246.extra 4))⟩]

private def edges1246 : List (code1246.Vertex × code1246.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1246.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1246.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1246.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1246.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1246.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1246.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1246.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1246.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1246.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1246.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1246.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1246.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1246.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1246.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1246.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1246.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1246.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1246.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1246.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1246.extra 4))⟩, Sum.inl 3)]

private theorem increasing1246 : MostafaCompact.increasing (vertices1246.toList.map (vertexKey code1246)) = true := Eq.refl true

private theorem verticesChecked1246 : (letI := codeOrder code1246; vertexVector code1246.Vertex) = vertices1246 :=
  vertexVector_of_increasing code1246 vertices1246 increasing1246

private theorem edgesChecked1246 : ((orderedEdges code1246) == edges1246) = true := Eq.refl true

private theorem adjRaw1246 : ((predecessorsFrom code1246 vertices1246 edges1246).toList == adj1246.toList) = true := Eq.refl true

private theorem adjChecked1246 : (letI := codeOrder code1246; indexedPredecessors code1246.graph) = adj1246 := by
  rw [← predecessorsFrom_eq, verticesChecked1246, beq_iff_eq.mp edgesChecked1246]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1246)

private theorem serial1246 : serialCode code1246 = [16, 291, 307, 560, 564] := Eq.refl [16, 291, 307, 560, 564]

private theorem decoded1246 : decodeKey 4 [16, 291, 307, 560, 564] = some code1246 := by
  rw [← serial1246]
  exact decodeKey_serial code1246 (by decide) (by decide +kernel)

private def code1247 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 1, 3].get⟩

private def adj1247 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 7], [6, 10, 11], [1, 5], [9, 10, 13], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 4], [2, 12], [11, 13], [4, 12]]

private def witness1247 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(5, 1), (4, 1), (2, 1), (5, 2), (0, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (5, 2), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 3), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (3, 1), (2, 1), (6, 3), (5, 2), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 2), (6, 3), (1, 1), (5, 2), (4, 2), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1247 : Vector Nat 14 := #v[0, 124, 143, 89, 143, 99, 111, 89, 99, 111, 70, 44, 28, 44]

private theorem bfs1247 : bfsCheck 14 (adjData adj1247) (witnessData witness1247) = true := Eq.refl true

private theorem scores1247 : scoresCheck 14 6 (witnessData witness1247) scaled1247.toList = true := Eq.refl true

private theorem margin1247 : marginCheck 14 (adjData adj1247) scaled1247.toList = true := Eq.refl true

private def vertices1247 : Vector code1247.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1247.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1247.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1247.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1247.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1247.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1247.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1247.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1247.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1247.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1247.extra 4))⟩]

private def edges1247 : List (code1247.Vertex × code1247.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1247.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1247.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1247.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1247.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1247.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1247.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1247.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1247.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1247.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1247.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1247.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1247.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1247.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1247.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1247.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1247.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1247.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1247.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1247.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1247.extra 4))⟩, Sum.inl 3)]

private theorem increasing1247 : MostafaCompact.increasing (vertices1247.toList.map (vertexKey code1247)) = true := Eq.refl true

private theorem verticesChecked1247 : (letI := codeOrder code1247; vertexVector code1247.Vertex) = vertices1247 :=
  vertexVector_of_increasing code1247 vertices1247 increasing1247

private theorem edgesChecked1247 : ((orderedEdges code1247) == edges1247) = true := Eq.refl true

private theorem adjRaw1247 : ((predecessorsFrom code1247 vertices1247 edges1247).toList == adj1247.toList) = true := Eq.refl true

private theorem adjChecked1247 : (letI := codeOrder code1247; indexedPredecessors code1247.graph) = adj1247 := by
  rw [← predecessorsFrom_eq, verticesChecked1247, beq_iff_eq.mp edgesChecked1247]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1247)

private theorem serial1247 : serialCode code1247 = [16, 291, 307, 561, 563] := Eq.refl [16, 291, 307, 561, 563]

private theorem decoded1247 : decodeKey 4 [16, 291, 307, 561, 563] = some code1247 := by
  rw [← serial1247]
  exact decodeKey_serial code1247 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1236).take 12 = [[16, 290, 307, 560, 565], [16, 290, 307, 561, 564], [16, 290, 307, 562, 563], [16, 290, 308, 560, 564], [16, 290, 308, 561, 563], [16, 290, 308, 562, 562], [16, 290, 309, 560, 563], [16, 290, 309, 561, 562], [16, 290, 310, 560, 562], [16, 290, 310, 561, 561], [16, 291, 307, 560, 564], [16, 291, 307, 561, 563]] :=
  Eq.refl [[16, 290, 307, 560, 565], [16, 290, 307, 561, 564], [16, 290, 307, 562, 563], [16, 290, 308, 560, 564], [16, 290, 308, 561, 563], [16, 290, 308, 562, 562], [16, 290, 309, 560, 563], [16, 290, 309, 561, 562], [16, 290, 310, 560, 562], [16, 290, 310, 561, 561], [16, 291, 307, 560, 564], [16, 291, 307, 561, 563]]

theorem slice1236 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1236 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1236 (MostafaFinal.strict_of_compact code1236 adj1236 witness1236
    scaled1236 2 adjChecked1236.symm bfs1236 scores1236 margin1236)
  (scoresOn_cons decoded1237 (MostafaFinal.strict_of_compact code1237 adj1237 witness1237
    scaled1237 2 adjChecked1237.symm bfs1237 scores1237 margin1237)
  (scoresOn_cons decoded1238 (MostafaFinal.strict_of_compact code1238 adj1238 witness1238
    scaled1238 2 adjChecked1238.symm bfs1238 scores1238 margin1238)
  (scoresOn_cons decoded1239 (MostafaFinal.strict_of_compact code1239 adj1239 witness1239
    scaled1239 2 adjChecked1239.symm bfs1239 scores1239 margin1239)
  (scoresOn_cons decoded1240 (MostafaFinal.strict_of_compact code1240 adj1240 witness1240
    scaled1240 6 adjChecked1240.symm bfs1240 scores1240 margin1240)
  (scoresOn_cons decoded1241 (MostafaFinal.strict_of_compact code1241 adj1241 witness1241
    scaled1241 2 adjChecked1241.symm bfs1241 scores1241 margin1241)
  (scoresOn_cons decoded1242 (MostafaFinal.strict_of_compact code1242 adj1242 witness1242
    scaled1242 2 adjChecked1242.symm bfs1242 scores1242 margin1242)
  (scoresOn_cons decoded1243 (MostafaFinal.strict_of_compact code1243 adj1243 witness1243
    scaled1243 2 adjChecked1243.symm bfs1243 scores1243 margin1243)
  (scoresOn_cons decoded1244 (MostafaFinal.strict_of_compact code1244 adj1244 witness1244
    scaled1244 2 adjChecked1244.symm bfs1244 scores1244 margin1244)
  (scoresOn_cons decoded1245 (MostafaFinal.strict_of_compact code1245 adj1245 witness1245
    scaled1245 6 adjChecked1245.symm bfs1245 scores1245 margin1245)
  (scoresOn_cons decoded1246 (MostafaFinal.strict_of_compact code1246 adj1246 witness1246
    scaled1246 2 adjChecked1246.symm bfs1246 scores1246 margin1246)
  (scoresOn_cons decoded1247 (MostafaFinal.strict_of_compact code1247 adj1247 witness1247
    scaled1247 6 adjChecked1247.symm bfs1247 scores1247 margin1247)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1236N12
