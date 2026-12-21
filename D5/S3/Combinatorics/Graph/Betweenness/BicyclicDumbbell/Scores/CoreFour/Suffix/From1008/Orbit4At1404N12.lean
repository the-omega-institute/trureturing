/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1404N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1404 through 1415. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1404N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1404 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 3, 1, 2].get⟩

private def adj1404 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 11, 12], [9, 11, 13], [3, 10], [2, 8], [7, 9], [5, 8], [2, 6], [4, 5], [4, 13], [5, 12]]

private def witness1404 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (7, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (6, 1), (6, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (5, 1), (5, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (4, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (3, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1404 : Vector Nat 14 := #v[0, 24, 90, 44, 56, 16, 60, 27, 17, 10, 72, 16, 15, 5]

private theorem bfs1404 : bfsCheck 14 (adjData adj1404) (witnessData witness1404) = true := Eq.refl true

private theorem scores1404 : scoresCheck 14 2 (witnessData witness1404) scaled1404.toList = true := Eq.refl true

private theorem margin1404 : marginCheck 14 (adjData adj1404) scaled1404.toList = true := Eq.refl true

private def vertices1404 : Vector code1404.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1404.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1404.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1404.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1404.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1404.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1404.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1404.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1404.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1404.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1404.extra 4))⟩]

private def edges1404 : List (code1404.Vertex × code1404.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1404.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1404.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1404.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1404.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1404.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1404.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1404.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1404.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1404.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1404.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1404.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1404.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1404.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1404.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1404.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1404.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1404.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1404.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1404.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1404.extra 4))⟩, Sum.inl 3)]

private theorem increasing1404 : MostafaCompact.increasing (vertices1404.toList.map (vertexKey code1404)) = true := Eq.refl true

private theorem verticesChecked1404 : (letI := codeOrder code1404; vertexVector code1404.Vertex) = vertices1404 :=
  vertexVector_of_increasing code1404 vertices1404 increasing1404

private theorem edgesChecked1404 : ((orderedEdges code1404) == edges1404) = true := Eq.refl true

private theorem adjRaw1404 : ((predecessorsFrom code1404 vertices1404 edges1404).toList == adj1404.toList) = true := Eq.refl true

private theorem adjChecked1404 : (letI := codeOrder code1404; indexedPredecessors code1404.graph) = adj1404 := by
  rw [← predecessorsFrom_eq, verticesChecked1404, beq_iff_eq.mp edgesChecked1404]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1404)

private theorem serial1404 : serialCode code1404 = [20, 288, 307, 561, 562] := Eq.refl [20, 288, 307, 561, 562]

private theorem decoded1404 : decodeKey 4 [20, 288, 307, 561, 562] = some code1404 := by
  rw [← serial1404]
  exact decodeKey_serial code1404 (by decide) (by decide +kernel)

private def code1405 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 4, 0, 2].get⟩

private def adj1405 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 12], [4, 11, 13], [3, 10], [2, 8], [7, 9], [8, 11], [2, 6], [5, 9], [4, 13], [5, 12]]

private def witness1405 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (8, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (7, 1), (6, 1), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (6, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (4, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 1), (4, 1), (4, 2), (3, 1), (3, 2), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (1, 1), (5, 2), (4, 2), (4, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1405 : Vector Nat 14 := #v[0, 24, 92, 44, 59, 34, 60, 28, 16, 8, 72, 12, 8, 3]

private theorem bfs1405 : bfsCheck 14 (adjData adj1405) (witnessData witness1405) = true := Eq.refl true

private theorem scores1405 : scoresCheck 14 2 (witnessData witness1405) scaled1405.toList = true := Eq.refl true

private theorem margin1405 : marginCheck 14 (adjData adj1405) scaled1405.toList = true := Eq.refl true

private def vertices1405 : Vector code1405.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1405.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1405.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1405.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1405.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1405.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1405.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1405.extra 0))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1405.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1405.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1405.extra 4))⟩]

private def edges1405 : List (code1405.Vertex × code1405.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1405.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1405.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1405.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1405.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1405.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1405.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1405.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1405.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1405.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1405.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1405.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1405.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1405.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1405.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1405.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1405.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1405.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1405.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1405.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1405.extra 4))⟩, Sum.inl 3)]

private theorem increasing1405 : MostafaCompact.increasing (vertices1405.toList.map (vertexKey code1405)) = true := Eq.refl true

private theorem verticesChecked1405 : (letI := codeOrder code1405; vertexVector code1405.Vertex) = vertices1405 :=
  vertexVector_of_increasing code1405 vertices1405 increasing1405

private theorem edgesChecked1405 : ((orderedEdges code1405) == edges1405) = true := Eq.refl true

private theorem adjRaw1405 : ((predecessorsFrom code1405 vertices1405 edges1405).toList == adj1405.toList) = true := Eq.refl true

private theorem adjChecked1405 : (letI := codeOrder code1405; indexedPredecessors code1405.graph) = adj1405 := by
  rw [← predecessorsFrom_eq, verticesChecked1405, beq_iff_eq.mp edgesChecked1405]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1405)

private theorem serial1405 : serialCode code1405 = [20, 288, 308, 560, 562] := Eq.refl [20, 288, 308, 560, 562]

private theorem decoded1405 : decodeKey 4 [20, 288, 308, 560, 562] = some code1405 := by
  rw [← serial1405]
  exact decodeKey_serial code1405 (by decide) (by decide +kernel)

private def code1406 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 4, 1, 1].get⟩

private def adj1406 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 12, 13], [11, 12, 13], [3, 10], [2, 8], [7, 9], [8, 11], [2, 6], [5, 9], [4, 5], [4, 5]]

private def witness1406 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 2), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (9, 3), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 2), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (8, 3), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (4, 3), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (7, 3), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 2), (3, 1), (2, 1), (3, 1), (4, 3), (2, 1), (3, 2), (1, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (0, 1), (5, 2), (4, 3), (3, 1), (2, 1), (4, 2), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 2), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (6, 3), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (4, 3), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (4, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 3), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (5, 3), (3, 1), (3, 1)], #v[(9, 3), (8, 3), (4, 3), (7, 3), (3, 2), (1, 1), (6, 3), (3, 1), (2, 1), (1, 1), (5, 3), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1406 : Vector Nat 14 := #v[0, 72, 276, 132, 157, 67, 180, 98, 64, 38, 216, 36, 40, 40]

private theorem bfs1406 : bfsCheck 14 (adjData adj1406) (witnessData witness1406) = true := Eq.refl true

private theorem scores1406 : scoresCheck 14 6 (witnessData witness1406) scaled1406.toList = true := Eq.refl true

private theorem margin1406 : marginCheck 14 (adjData adj1406) scaled1406.toList = true := Eq.refl true

private def vertices1406 : Vector code1406.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1406.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1406.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1406.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1406.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1406.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1406.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1406.extra 0))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1406.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1406.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1406.extra 4))⟩]

private def edges1406 : List (code1406.Vertex × code1406.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1406.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1406.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1406.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1406.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1406.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1406.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1406.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1406.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1406.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1406.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1406.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1406.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1406.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1406.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1406.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1406.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1406.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1406.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1406.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1406.extra 4))⟩, Sum.inl 3)]

private theorem increasing1406 : MostafaCompact.increasing (vertices1406.toList.map (vertexKey code1406)) = true := Eq.refl true

private theorem verticesChecked1406 : (letI := codeOrder code1406; vertexVector code1406.Vertex) = vertices1406 :=
  vertexVector_of_increasing code1406 vertices1406 increasing1406

private theorem edgesChecked1406 : ((orderedEdges code1406) == edges1406) = true := Eq.refl true

private theorem adjRaw1406 : ((predecessorsFrom code1406 vertices1406 edges1406).toList == adj1406.toList) = true := Eq.refl true

private theorem adjChecked1406 : (letI := codeOrder code1406; indexedPredecessors code1406.graph) = adj1406 := by
  rw [← predecessorsFrom_eq, verticesChecked1406, beq_iff_eq.mp edgesChecked1406]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1406)

private theorem serial1406 : serialCode code1406 = [20, 288, 308, 561, 561] := Eq.refl [20, 288, 308, 561, 561]

private theorem decoded1406 : decodeKey 4 [20, 288, 308, 561, 561] = some code1406 := by
  rw [← serial1406]
  exact decodeKey_serial code1406 (by decide) (by decide +kernel)

private def code1407 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 0, 4].get⟩

private def adj1407 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 6, 10], [2, 4], [4, 8, 13], [3, 9], [2, 6], [2, 7], [4, 11], [10, 12], [11, 13], [6, 12]]

private def witness1407 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (3, 2), (6, 1), (4, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 2), (4, 2), (2, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1407 : Vector Nat 14 := #v[0, 24, 82, 44, 41, 36, 41, 60, 36, 72, 20, 5, 5, 20]

private theorem bfs1407 : bfsCheck 14 (adjData adj1407) (witnessData witness1407) = true := Eq.refl true

private theorem scores1407 : scoresCheck 14 2 (witnessData witness1407) scaled1407.toList = true := Eq.refl true

private theorem margin1407 : marginCheck 14 (adjData adj1407) scaled1407.toList = true := Eq.refl true

private def vertices1407 : Vector code1407.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1407.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1407.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1407.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1407.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1407.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1407.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1407.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1407.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1407.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1407.extra 4))⟩]

private def edges1407 : List (code1407.Vertex × code1407.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1407.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1407.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1407.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1407.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1407.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1407.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1407.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1407.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1407.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1407.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1407.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1407.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1407.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1407.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1407.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1407.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1407.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1407.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1407.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1407.extra 4))⟩, Sum.inl 3)]

private theorem increasing1407 : MostafaCompact.increasing (vertices1407.toList.map (vertexKey code1407)) = true := Eq.refl true

private theorem verticesChecked1407 : (letI := codeOrder code1407; vertexVector code1407.Vertex) = vertices1407 :=
  vertexVector_of_increasing code1407 vertices1407 increasing1407

private theorem edgesChecked1407 : ((orderedEdges code1407) == edges1407) = true := Eq.refl true

private theorem adjRaw1407 : ((predecessorsFrom code1407 vertices1407 edges1407).toList == adj1407.toList) = true := Eq.refl true

private theorem adjChecked1407 : (letI := codeOrder code1407; indexedPredecessors code1407.graph) = adj1407 := by
  rw [← predecessorsFrom_eq, verticesChecked1407, beq_iff_eq.mp edgesChecked1407]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1407)

private theorem serial1407 : serialCode code1407 = [20, 289, 305, 560, 564] := Eq.refl [20, 289, 305, 560, 564]

private theorem decoded1407 : decodeKey 4 [20, 289, 305, 560, 564] = some code1407 := by
  rw [← serial1407]
  exact decodeKey_serial code1407 (by decide) (by decide +kernel)

private def code1408 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 1, 3].get⟩

private def adj1408 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 10, 11], [2, 4], [8, 10, 13], [3, 9], [2, 6], [2, 7], [4, 6], [4, 12], [11, 13], [6, 12]]

private def witness1408 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 2), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 2), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 2), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (3, 2), (5, 1), (4, 3), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (2, 1), (6, 2), (3, 1), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 2), (4, 3), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1408 : Vector Nat 14 := #v[0, 72, 256, 132, 113, 113, 113, 180, 113, 216, 22, 38, 16, 38]

private theorem bfs1408 : bfsCheck 14 (adjData adj1408) (witnessData witness1408) = true := Eq.refl true

private theorem scores1408 : scoresCheck 14 6 (witnessData witness1408) scaled1408.toList = true := Eq.refl true

private theorem margin1408 : marginCheck 14 (adjData adj1408) scaled1408.toList = true := Eq.refl true

private def vertices1408 : Vector code1408.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1408.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1408.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1408.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1408.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1408.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1408.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1408.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1408.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1408.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1408.extra 4))⟩]

private def edges1408 : List (code1408.Vertex × code1408.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1408.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1408.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1408.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1408.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1408.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1408.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1408.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1408.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1408.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1408.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1408.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1408.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1408.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1408.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1408.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1408.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1408.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1408.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1408.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1408.extra 4))⟩, Sum.inl 3)]

private theorem increasing1408 : MostafaCompact.increasing (vertices1408.toList.map (vertexKey code1408)) = true := Eq.refl true

private theorem verticesChecked1408 : (letI := codeOrder code1408; vertexVector code1408.Vertex) = vertices1408 :=
  vertexVector_of_increasing code1408 vertices1408 increasing1408

private theorem edgesChecked1408 : ((orderedEdges code1408) == edges1408) = true := Eq.refl true

private theorem adjRaw1408 : ((predecessorsFrom code1408 vertices1408 edges1408).toList == adj1408.toList) = true := Eq.refl true

private theorem adjChecked1408 : (letI := codeOrder code1408; indexedPredecessors code1408.graph) = adj1408 := by
  rw [← predecessorsFrom_eq, verticesChecked1408, beq_iff_eq.mp edgesChecked1408]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1408)

private theorem serial1408 : serialCode code1408 = [20, 289, 305, 561, 563] := Eq.refl [20, 289, 305, 561, 563]

private theorem decoded1408 : decodeKey 4 [20, 289, 305, 561, 563] = some code1408 := by
  rw [← serial1408]
  exact decodeKey_serial code1408 (by decide) (by decide +kernel)

private def code1409 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 2, 2].get⟩

private def adj1409 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 10, 12], [2, 4], [8, 11, 13], [3, 9], [2, 6], [2, 7], [4, 11], [6, 10], [4, 13], [6, 12]]

private def witness1409 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 1), (8, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 1), (7, 1), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 1), (6, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 2), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (3, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1409 : Vector Nat 14 := #v[0, 24, 86, 44, 36, 38, 36, 60, 38, 72, 6, 6, 6, 6]

private theorem bfs1409 : bfsCheck 14 (adjData adj1409) (witnessData witness1409) = true := Eq.refl true

private theorem scores1409 : scoresCheck 14 2 (witnessData witness1409) scaled1409.toList = true := Eq.refl true

private theorem margin1409 : marginCheck 14 (adjData adj1409) scaled1409.toList = true := Eq.refl true

private def vertices1409 : Vector code1409.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1409.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1409.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1409.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1409.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1409.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1409.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1409.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1409.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1409.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1409.extra 4))⟩]

private def edges1409 : List (code1409.Vertex × code1409.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1409.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1409.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1409.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1409.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1409.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1409.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1409.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1409.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1409.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1409.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1409.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1409.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1409.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1409.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1409.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1409.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1409.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1409.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1409.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1409.extra 4))⟩, Sum.inl 3)]

private theorem increasing1409 : MostafaCompact.increasing (vertices1409.toList.map (vertexKey code1409)) = true := Eq.refl true

private theorem verticesChecked1409 : (letI := codeOrder code1409; vertexVector code1409.Vertex) = vertices1409 :=
  vertexVector_of_increasing code1409 vertices1409 increasing1409

private theorem edgesChecked1409 : ((orderedEdges code1409) == edges1409) = true := Eq.refl true

private theorem adjRaw1409 : ((predecessorsFrom code1409 vertices1409 edges1409).toList == adj1409.toList) = true := Eq.refl true

private theorem adjChecked1409 : (letI := codeOrder code1409; indexedPredecessors code1409.graph) = adj1409 := by
  rw [← predecessorsFrom_eq, verticesChecked1409, beq_iff_eq.mp edgesChecked1409]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1409)

private theorem serial1409 : serialCode code1409 = [20, 289, 305, 562, 562] := Eq.refl [20, 289, 305, 562, 562]

private theorem decoded1409 : decodeKey 4 [20, 289, 305, 562, 562] = some code1409 := by
  rw [← serial1409]
  exact decodeKey_serial code1409 (by decide) (by decide +kernel)

private def code1410 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 2, 0, 3].get⟩

private def adj1410 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 11], [2, 4], [4, 9, 13], [3, 10], [2, 9], [6, 8], [2, 7], [4, 12], [11, 13], [6, 12]]

private def witness1410 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 2), (3, 1), (6, 1), (7, 1), (4, 1), (8, 1), (9, 1), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 2), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1), (8, 1), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1), (7, 1), (7, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (0, 1), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1), (6, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (5, 1), (5, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (4, 2), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (2, 1), (6, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (2, 1), (5, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1410 : Vector Nat 14 := #v[0, 24, 85, 44, 51, 50, 31, 60, 25, 20, 72, 16, 2, 6]

private theorem bfs1410 : bfsCheck 14 (adjData adj1410) (witnessData witness1410) = true := Eq.refl true

private theorem scores1410 : scoresCheck 14 2 (witnessData witness1410) scaled1410.toList = true := Eq.refl true

private theorem margin1410 : marginCheck 14 (adjData adj1410) scaled1410.toList = true := Eq.refl true

private def vertices1410 : Vector code1410.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1410.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1410.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1410.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1410.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1410.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1410.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1410.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1410.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1410.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1410.extra 4))⟩]

private def edges1410 : List (code1410.Vertex × code1410.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1410.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1410.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1410.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1410.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1410.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1410.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1410.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1410.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1410.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1410.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1410.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1410.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1410.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1410.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1410.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1410.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1410.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1410.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1410.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1410.extra 4))⟩, Sum.inl 3)]

private theorem increasing1410 : MostafaCompact.increasing (vertices1410.toList.map (vertexKey code1410)) = true := Eq.refl true

private theorem verticesChecked1410 : (letI := codeOrder code1410; vertexVector code1410.Vertex) = vertices1410 :=
  vertexVector_of_increasing code1410 vertices1410 increasing1410

private theorem edgesChecked1410 : ((orderedEdges code1410) == edges1410) = true := Eq.refl true

private theorem adjRaw1410 : ((predecessorsFrom code1410 vertices1410 edges1410).toList == adj1410.toList) = true := Eq.refl true

private theorem adjChecked1410 : (letI := codeOrder code1410; indexedPredecessors code1410.graph) = adj1410 := by
  rw [← predecessorsFrom_eq, verticesChecked1410, beq_iff_eq.mp edgesChecked1410]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1410)

private theorem serial1410 : serialCode code1410 = [20, 289, 306, 560, 563] := Eq.refl [20, 289, 306, 560, 563]

private theorem decoded1410 : decodeKey 4 [20, 289, 306, 560, 563] = some code1410 := by
  rw [← serial1410]
  exact decodeKey_serial code1410 (by decide) (by decide +kernel)

private def code1411 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 2, 1, 2].get⟩

private def adj1411 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 11, 12], [2, 4], [9, 11, 13], [3, 10], [2, 9], [6, 8], [2, 7], [4, 6], [4, 13], [6, 12]]

private def witness1411 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (4, 1), (8, 1), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1), (7, 1), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (4, 1), (5, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (4, 2), (3, 1), (4, 1), (2, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (2, 1), (5, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1411 : Vector Nat 14 := #v[0, 24, 87, 44, 41, 45, 21, 60, 32, 25, 72, 6, 10, 5]

private theorem bfs1411 : bfsCheck 14 (adjData adj1411) (witnessData witness1411) = true := Eq.refl true

private theorem scores1411 : scoresCheck 14 2 (witnessData witness1411) scaled1411.toList = true := Eq.refl true

private theorem margin1411 : marginCheck 14 (adjData adj1411) scaled1411.toList = true := Eq.refl true

private def vertices1411 : Vector code1411.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1411.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1411.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1411.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1411.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1411.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1411.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1411.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1411.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1411.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1411.extra 4))⟩]

private def edges1411 : List (code1411.Vertex × code1411.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1411.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1411.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1411.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1411.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1411.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1411.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1411.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1411.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1411.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1411.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1411.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1411.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1411.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1411.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1411.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1411.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1411.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1411.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1411.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1411.extra 4))⟩, Sum.inl 3)]

private theorem increasing1411 : MostafaCompact.increasing (vertices1411.toList.map (vertexKey code1411)) = true := Eq.refl true

private theorem verticesChecked1411 : (letI := codeOrder code1411; vertexVector code1411.Vertex) = vertices1411 :=
  vertexVector_of_increasing code1411 vertices1411 increasing1411

private theorem edgesChecked1411 : ((orderedEdges code1411) == edges1411) = true := Eq.refl true

private theorem adjRaw1411 : ((predecessorsFrom code1411 vertices1411 edges1411).toList == adj1411.toList) = true := Eq.refl true

private theorem adjChecked1411 : (letI := codeOrder code1411; indexedPredecessors code1411.graph) = adj1411 := by
  rw [← predecessorsFrom_eq, verticesChecked1411, beq_iff_eq.mp edgesChecked1411]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1411)

private theorem serial1411 : serialCode code1411 = [20, 289, 306, 561, 562] := Eq.refl [20, 289, 306, 561, 562]

private theorem decoded1411 : decodeKey 4 [20, 289, 306, 561, 562] = some code1411 := by
  rw [← serial1411]
  exact decodeKey_serial code1411 (by decide) (by decide +kernel)

private def code1412 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 3, 0, 2].get⟩

private def adj1412 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 6, 12], [2, 4], [4, 10, 13], [3, 11], [2, 9], [8, 10], [6, 9], [2, 7], [4, 13], [6, 12]]

private def witness1412 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (7, 1), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (4, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (4, 1), (5, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 2), (5, 1), (4, 1), (4, 2), (3, 2), (4, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 2), (3, 2), (1, 1), (6, 2), (4, 1), (3, 1), (2, 1), (5, 2), (1, 1), (0, 1)]]

private def scaled1412 : Vector Nat 14 := #v[0, 24, 88, 44, 49, 52, 24, 60, 26, 18, 12, 72, 8, 3]

private theorem bfs1412 : bfsCheck 14 (adjData adj1412) (witnessData witness1412) = true := Eq.refl true

private theorem scores1412 : scoresCheck 14 2 (witnessData witness1412) scaled1412.toList = true := Eq.refl true

private theorem margin1412 : marginCheck 14 (adjData adj1412) scaled1412.toList = true := Eq.refl true

private def vertices1412 : Vector code1412.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1412.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1412.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1412.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1412.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1412.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1412.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1412.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1412.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1412.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1412.extra 4))⟩]

private def edges1412 : List (code1412.Vertex × code1412.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1412.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1412.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1412.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1412.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1412.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1412.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1412.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1412.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1412.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1412.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1412.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1412.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1412.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1412.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1412.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1412.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1412.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1412.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1412.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1412.extra 4))⟩, Sum.inl 3)]

private theorem increasing1412 : MostafaCompact.increasing (vertices1412.toList.map (vertexKey code1412)) = true := Eq.refl true

private theorem verticesChecked1412 : (letI := codeOrder code1412; vertexVector code1412.Vertex) = vertices1412 :=
  vertexVector_of_increasing code1412 vertices1412 increasing1412

private theorem edgesChecked1412 : ((orderedEdges code1412) == edges1412) = true := Eq.refl true

private theorem adjRaw1412 : ((predecessorsFrom code1412 vertices1412 edges1412).toList == adj1412.toList) = true := Eq.refl true

private theorem adjChecked1412 : (letI := codeOrder code1412; indexedPredecessors code1412.graph) = adj1412 := by
  rw [← predecessorsFrom_eq, verticesChecked1412, beq_iff_eq.mp edgesChecked1412]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1412)

private theorem serial1412 : serialCode code1412 = [20, 289, 307, 560, 562] := Eq.refl [20, 289, 307, 560, 562]

private theorem decoded1412 : decodeKey 4 [20, 289, 307, 560, 562] = some code1412 := by
  rw [← serial1412]
  exact decodeKey_serial code1412 (by decide) (by decide +kernel)

private def code1413 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 3, 1, 1].get⟩

private def adj1413 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 12, 13], [2, 4], [10, 12, 13], [3, 11], [2, 9], [8, 10], [6, 9], [2, 7], [4, 6], [4, 6]]

private def witness1413 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (9, 3), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (8, 3), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (4, 3), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (7, 3), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1), (3, 1), (4, 3), (3, 2), (3, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1), (2, 1)], #v[(9, 3), (8, 3), (4, 3), (7, 3), (2, 2), (3, 2), (0, 1), (6, 3), (3, 1), (2, 1), (1, 1), (5, 3), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 3), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 2), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (4, 3), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 2), (4, 3), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (5, 3), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (0, 1), (2, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (2, 2), (0, 1)]]

private def scaled1413 : Vector Nat 14 := #v[0, 72, 268, 132, 127, 146, 47, 180, 94, 68, 46, 216, 25, 25]

private theorem bfs1413 : bfsCheck 14 (adjData adj1413) (witnessData witness1413) = true := Eq.refl true

private theorem scores1413 : scoresCheck 14 6 (witnessData witness1413) scaled1413.toList = true := Eq.refl true

private theorem margin1413 : marginCheck 14 (adjData adj1413) scaled1413.toList = true := Eq.refl true

private def vertices1413 : Vector code1413.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1413.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1413.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1413.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1413.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1413.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1413.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1413.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1413.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1413.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1413.extra 4))⟩]

private def edges1413 : List (code1413.Vertex × code1413.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1413.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1413.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1413.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1413.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1413.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1413.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1413.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1413.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1413.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1413.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1413.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1413.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1413.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1413.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1413.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1413.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1413.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1413.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1413.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1413.extra 4))⟩, Sum.inl 3)]

private theorem increasing1413 : MostafaCompact.increasing (vertices1413.toList.map (vertexKey code1413)) = true := Eq.refl true

private theorem verticesChecked1413 : (letI := codeOrder code1413; vertexVector code1413.Vertex) = vertices1413 :=
  vertexVector_of_increasing code1413 vertices1413 increasing1413

private theorem edgesChecked1413 : ((orderedEdges code1413) == edges1413) = true := Eq.refl true

private theorem adjRaw1413 : ((predecessorsFrom code1413 vertices1413 edges1413).toList == adj1413.toList) = true := Eq.refl true

private theorem adjChecked1413 : (letI := codeOrder code1413; indexedPredecessors code1413.graph) = adj1413 := by
  rw [← predecessorsFrom_eq, verticesChecked1413, beq_iff_eq.mp edgesChecked1413]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1413)

private theorem serial1413 : serialCode code1413 = [20, 289, 307, 561, 561] := Eq.refl [20, 289, 307, 561, 561]

private theorem decoded1413 : decodeKey 4 [20, 289, 307, 561, 561] = some code1413 := by
  rw [← serial1413]
  exact decodeKey_serial code1413 (by decide) (by decide +kernel)

private def code1414 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 2, 2, 0, 2].get⟩

private def adj1414 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 9, 11], [1, 8], [6, 7, 12], [2, 7], [4, 10, 13], [4, 5], [3, 11], [2, 10], [6, 9], [2, 8], [4, 13], [6, 12]]

private def witness1414 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (8, 1), (6, 1), (8, 1), (7, 1), (3, 1), (6, 1), (7, 1), (4, 1), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (7, 1), (5, 1), (7, 1), (6, 1), (2, 1), (5, 1), (6, 1), (3, 1), (8, 1), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (6, 1), (4, 1), (6, 1), (5, 1), (1, 1), (4, 1), (5, 1), (2, 1), (7, 1), (7, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (0, 1), (2, 1), (1, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (2, 2), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (1, 1), (3, 1), (2, 2), (2, 1), (6, 1), (4, 2), (3, 2), (5, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 2), (4, 2), (1, 1), (3, 2), (6, 1), (3, 1), (2, 1), (5, 1), (1, 1), (0, 1)]]

private def scaled1414 : Vector Nat 14 := #v[0, 24, 86, 44, 29, 38, 29, 32, 60, 38, 32, 72, 3, 3]

private theorem bfs1414 : bfsCheck 14 (adjData adj1414) (witnessData witness1414) = true := Eq.refl true

private theorem scores1414 : scoresCheck 14 2 (witnessData witness1414) scaled1414.toList = true := Eq.refl true

private theorem margin1414 : marginCheck 14 (adjData adj1414) scaled1414.toList = true := Eq.refl true

private def vertices1414 : Vector code1414.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1414.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1414.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1414.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1414.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1414.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1414.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1414.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1414.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1414.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1414.extra 4))⟩]

private def edges1414 : List (code1414.Vertex × code1414.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1414.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1414.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1414.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1414.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1414.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1414.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1414.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1414.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1414.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1414.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1414.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1414.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1414.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1414.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1414.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1414.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1414.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1414.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1414.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1414.extra 4))⟩, Sum.inl 3)]

private theorem increasing1414 : MostafaCompact.increasing (vertices1414.toList.map (vertexKey code1414)) = true := Eq.refl true

private theorem verticesChecked1414 : (letI := codeOrder code1414; vertexVector code1414.Vertex) = vertices1414 :=
  vertexVector_of_increasing code1414 vertices1414 increasing1414

private theorem edgesChecked1414 : ((orderedEdges code1414) == edges1414) = true := Eq.refl true

private theorem adjRaw1414 : ((predecessorsFrom code1414 vertices1414 edges1414).toList == adj1414.toList) = true := Eq.refl true

private theorem adjChecked1414 : (letI := codeOrder code1414; indexedPredecessors code1414.graph) = adj1414 := by
  rw [← predecessorsFrom_eq, verticesChecked1414, beq_iff_eq.mp edgesChecked1414]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1414)

private theorem serial1414 : serialCode code1414 = [20, 290, 306, 560, 562] := Eq.refl [20, 290, 306, 560, 562]

private theorem decoded1414 : decodeKey 4 [20, 290, 306, 560, 562] = some code1414 := by
  rw [← serial1414]
  exact decodeKey_serial code1414 (by decide) (by decide +kernel)

private def code1415 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 2, 2, 1, 1].get⟩

private def adj1415 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 9, 11], [1, 8], [7, 12, 13], [2, 7], [10, 12, 13], [4, 5], [3, 11], [2, 10], [6, 9], [2, 8], [4, 6], [4, 6]]

private def witness1415 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (8, 1), (6, 1), (8, 1), (7, 1), (3, 1), (6, 1), (7, 1), (4, 1), (9, 2), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (7, 1), (5, 1), (7, 1), (6, 1), (2, 1), (5, 1), (6, 1), (3, 1), (8, 2), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (6, 1), (4, 1), (6, 1), (5, 1), (1, 1), (4, 1), (5, 1), (2, 1), (7, 2), (7, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (0, 1), (2, 1), (2, 2), (1, 1), (5, 1), (4, 3), (3, 2), (4, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (4, 3), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 2), (4, 3), (0, 1), (3, 2), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (3, 2), (0, 1), (4, 1), (3, 1), (4, 3), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 2), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (4, 3), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (3, 1), (1, 1), (4, 3), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 2), (5, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (1, 1), (3, 1), (1, 1), (2, 1), (6, 2), (3, 1), (2, 1), (5, 2), (0, 1), (2, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (1, 1), (3, 1), (1, 1), (2, 1), (6, 2), (3, 1), (2, 1), (5, 2), (2, 2), (0, 1)]]

private def scaled1415 : Vector Nat 14 := #v[0, 72, 264, 132, 77, 118, 77, 96, 180, 118, 96, 216, 15, 15]

private theorem bfs1415 : bfsCheck 14 (adjData adj1415) (witnessData witness1415) = true := Eq.refl true

private theorem scores1415 : scoresCheck 14 6 (witnessData witness1415) scaled1415.toList = true := Eq.refl true

private theorem margin1415 : marginCheck 14 (adjData adj1415) scaled1415.toList = true := Eq.refl true

private def vertices1415 : Vector code1415.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1415.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1415.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1415.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1415.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1415.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1415.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1415.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1415.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1415.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1415.extra 4))⟩]

private def edges1415 : List (code1415.Vertex × code1415.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1415.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1415.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1415.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1415.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1415.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1415.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1415.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1415.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1415.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1415.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1415.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1415.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1415.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1415.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1415.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1415.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1415.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1415.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1415.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1415.extra 4))⟩, Sum.inl 3)]

private theorem increasing1415 : MostafaCompact.increasing (vertices1415.toList.map (vertexKey code1415)) = true := Eq.refl true

private theorem verticesChecked1415 : (letI := codeOrder code1415; vertexVector code1415.Vertex) = vertices1415 :=
  vertexVector_of_increasing code1415 vertices1415 increasing1415

private theorem edgesChecked1415 : ((orderedEdges code1415) == edges1415) = true := Eq.refl true

private theorem adjRaw1415 : ((predecessorsFrom code1415 vertices1415 edges1415).toList == adj1415.toList) = true := Eq.refl true

private theorem adjChecked1415 : (letI := codeOrder code1415; indexedPredecessors code1415.graph) = adj1415 := by
  rw [← predecessorsFrom_eq, verticesChecked1415, beq_iff_eq.mp edgesChecked1415]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1415)

private theorem serial1415 : serialCode code1415 = [20, 290, 306, 561, 561] := Eq.refl [20, 290, 306, 561, 561]

private theorem decoded1415 : decodeKey 4 [20, 290, 306, 561, 561] = some code1415 := by
  rw [← serial1415]
  exact decodeKey_serial code1415 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1404).take 12 = [[20, 288, 307, 561, 562], [20, 288, 308, 560, 562], [20, 288, 308, 561, 561], [20, 289, 305, 560, 564], [20, 289, 305, 561, 563], [20, 289, 305, 562, 562], [20, 289, 306, 560, 563], [20, 289, 306, 561, 562], [20, 289, 307, 560, 562], [20, 289, 307, 561, 561], [20, 290, 306, 560, 562], [20, 290, 306, 561, 561]] :=
  Eq.refl [[20, 288, 307, 561, 562], [20, 288, 308, 560, 562], [20, 288, 308, 561, 561], [20, 289, 305, 560, 564], [20, 289, 305, 561, 563], [20, 289, 305, 562, 562], [20, 289, 306, 560, 563], [20, 289, 306, 561, 562], [20, 289, 307, 560, 562], [20, 289, 307, 561, 561], [20, 290, 306, 560, 562], [20, 290, 306, 561, 561]]

theorem slice1404 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1404 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1404 (MostafaFinal.strict_of_compact code1404 adj1404 witness1404
    scaled1404 2 adjChecked1404.symm bfs1404 scores1404 margin1404)
  (scoresOn_cons decoded1405 (MostafaFinal.strict_of_compact code1405 adj1405 witness1405
    scaled1405 2 adjChecked1405.symm bfs1405 scores1405 margin1405)
  (scoresOn_cons decoded1406 (MostafaFinal.strict_of_compact code1406 adj1406 witness1406
    scaled1406 6 adjChecked1406.symm bfs1406 scores1406 margin1406)
  (scoresOn_cons decoded1407 (MostafaFinal.strict_of_compact code1407 adj1407 witness1407
    scaled1407 2 adjChecked1407.symm bfs1407 scores1407 margin1407)
  (scoresOn_cons decoded1408 (MostafaFinal.strict_of_compact code1408 adj1408 witness1408
    scaled1408 6 adjChecked1408.symm bfs1408 scores1408 margin1408)
  (scoresOn_cons decoded1409 (MostafaFinal.strict_of_compact code1409 adj1409 witness1409
    scaled1409 2 adjChecked1409.symm bfs1409 scores1409 margin1409)
  (scoresOn_cons decoded1410 (MostafaFinal.strict_of_compact code1410 adj1410 witness1410
    scaled1410 2 adjChecked1410.symm bfs1410 scores1410 margin1410)
  (scoresOn_cons decoded1411 (MostafaFinal.strict_of_compact code1411 adj1411 witness1411
    scaled1411 2 adjChecked1411.symm bfs1411 scores1411 margin1411)
  (scoresOn_cons decoded1412 (MostafaFinal.strict_of_compact code1412 adj1412 witness1412
    scaled1412 2 adjChecked1412.symm bfs1412 scores1412 margin1412)
  (scoresOn_cons decoded1413 (MostafaFinal.strict_of_compact code1413 adj1413 witness1413
    scaled1413 6 adjChecked1413.symm bfs1413 scores1413 margin1413)
  (scoresOn_cons decoded1414 (MostafaFinal.strict_of_compact code1414 adj1414 witness1414
    scaled1414 2 adjChecked1414.symm bfs1414 scores1414 margin1414)
  (scoresOn_cons decoded1415 (MostafaFinal.strict_of_compact code1415 adj1415 witness1415
    scaled1415 6 adjChecked1415.symm bfs1415 scores1415 margin1415)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1404N12
