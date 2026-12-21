/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1416N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1416 through 1427. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1416N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1416 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 0, 5].get⟩

private def adj1416 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 8], [1, 6], [2, 5, 9], [2, 4, 13], [3, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1416 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (5, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (4, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (3, 1), (3, 1), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1416 : Vector Nat 14 := #v[0, 24, 84, 44, 41, 41, 60, 72, 80, 27, 13, 6, 13, 27]

private theorem bfs1416 : bfsCheck 14 (adjData adj1416) (witnessData witness1416) = true := Eq.refl true

private theorem scores1416 : scoresCheck 14 2 (witnessData witness1416) scaled1416.toList = true := Eq.refl true

private theorem margin1416 : marginCheck 14 (adjData adj1416) scaled1416.toList = true := Eq.refl true

private def vertices1416 : Vector code1416.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1416.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1416.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1416.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1416.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1416.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1416.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1416.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1416.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1416.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1416.extra 4))⟩]

private def edges1416 : List (code1416.Vertex × code1416.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1416.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1416.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1416.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1416.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1416.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1416.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1416.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1416.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1416.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1416.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1416.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1416.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1416.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1416.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1416.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1416.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1416.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1416.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1416.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1416.extra 4))⟩, Sum.inl 3)]

private theorem increasing1416 : MostafaCompact.increasing (vertices1416.toList.map (vertexKey code1416)) = true := Eq.refl true

private theorem verticesChecked1416 : (letI := codeOrder code1416; vertexVector code1416.Vertex) = vertices1416 :=
  vertexVector_of_increasing code1416 vertices1416 increasing1416

private theorem edgesChecked1416 : ((orderedEdges code1416) == edges1416) = true := Eq.refl true

private theorem adjRaw1416 : ((predecessorsFrom code1416 vertices1416 edges1416).toList == adj1416.toList) = true := Eq.refl true

private theorem adjChecked1416 : (letI := codeOrder code1416; indexedPredecessors code1416.graph) = adj1416 := by
  rw [← predecessorsFrom_eq, verticesChecked1416, beq_iff_eq.mp edgesChecked1416]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1416)

private theorem serial1416 : serialCode code1416 = [21, 288, 304, 560, 565] := Eq.refl [21, 288, 304, 560, 565]

private theorem decoded1416 : decodeKey 4 [21, 288, 304, 560, 565] = some code1416 := by
  rw [← serial1416]
  exact decodeKey_serial code1416 (by decide) (by decide +kernel)

private def code1417 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 1, 4].get⟩

private def adj1417 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 9], [1, 6], [2, 8, 10], [2, 8, 13], [3, 7], [6, 9], [4, 5], [2, 7], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1417 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 2), (5, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 2), (4, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 2), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 2), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (0, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 2), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (1, 1), (5, 2), (4, 2), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 2), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (1, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1417 : Vector Nat 14 := #v[0, 24, 87, 44, 41, 41, 60, 72, 3, 80, 20, 6, 6, 20]

private theorem bfs1417 : bfsCheck 14 (adjData adj1417) (witnessData witness1417) = true := Eq.refl true

private theorem scores1417 : scoresCheck 14 2 (witnessData witness1417) scaled1417.toList = true := Eq.refl true

private theorem margin1417 : marginCheck 14 (adjData adj1417) scaled1417.toList = true := Eq.refl true

private def vertices1417 : Vector code1417.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1417.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1417.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1417.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1417.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1417.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1417.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1417.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1417.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1417.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1417.extra 4))⟩]

private def edges1417 : List (code1417.Vertex × code1417.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1417.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1417.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1417.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1417.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1417.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1417.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1417.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1417.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1417.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1417.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1417.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1417.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1417.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1417.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1417.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1417.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1417.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1417.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1417.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1417.extra 4))⟩, Sum.inl 3)]

private theorem increasing1417 : MostafaCompact.increasing (vertices1417.toList.map (vertexKey code1417)) = true := Eq.refl true

private theorem verticesChecked1417 : (letI := codeOrder code1417; vertexVector code1417.Vertex) = vertices1417 :=
  vertexVector_of_increasing code1417 vertices1417 increasing1417

private theorem edgesChecked1417 : ((orderedEdges code1417) == edges1417) = true := Eq.refl true

private theorem adjRaw1417 : ((predecessorsFrom code1417 vertices1417 edges1417).toList == adj1417.toList) = true := Eq.refl true

private theorem adjChecked1417 : (letI := codeOrder code1417; indexedPredecessors code1417.graph) = adj1417 := by
  rw [← predecessorsFrom_eq, verticesChecked1417, beq_iff_eq.mp edgesChecked1417]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1417)

private theorem serial1417 : serialCode code1417 = [21, 288, 304, 561, 564] := Eq.refl [21, 288, 304, 561, 564]

private theorem decoded1417 : decodeKey 4 [21, 288, 304, 561, 564] = some code1417 := by
  rw [← serial1417]
  exact decodeKey_serial code1417 (by decide) (by decide +kernel)

private def code1418 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 2, 3].get⟩

private def adj1418 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 10], [1, 6], [2, 8, 11], [2, 9, 13], [3, 7], [6, 10], [4, 9], [5, 8], [2, 7], [4, 12], [11, 13], [5, 12]]

private def witness1418 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 1), (8, 1), (5, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 1), (7, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 1), (6, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 1), (5, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 1), (4, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 2), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (2, 1), (6, 2), (5, 2), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1418 : Vector Nat 14 := #v[0, 24, 88, 44, 42, 42, 60, 72, 4, 4, 80, 12, 4, 12]

private theorem bfs1418 : bfsCheck 14 (adjData adj1418) (witnessData witness1418) = true := Eq.refl true

private theorem scores1418 : scoresCheck 14 2 (witnessData witness1418) scaled1418.toList = true := Eq.refl true

private theorem margin1418 : marginCheck 14 (adjData adj1418) scaled1418.toList = true := Eq.refl true

private def vertices1418 : Vector code1418.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1418.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1418.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1418.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1418.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1418.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1418.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1418.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1418.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1418.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1418.extra 4))⟩]

private def edges1418 : List (code1418.Vertex × code1418.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1418.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1418.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1418.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1418.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1418.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1418.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1418.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1418.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1418.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1418.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1418.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1418.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1418.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1418.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1418.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1418.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1418.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1418.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1418.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1418.extra 4))⟩, Sum.inl 3)]

private theorem increasing1418 : MostafaCompact.increasing (vertices1418.toList.map (vertexKey code1418)) = true := Eq.refl true

private theorem verticesChecked1418 : (letI := codeOrder code1418; vertexVector code1418.Vertex) = vertices1418 :=
  vertexVector_of_increasing code1418 vertices1418 increasing1418

private theorem edgesChecked1418 : ((orderedEdges code1418) == edges1418) = true := Eq.refl true

private theorem adjRaw1418 : ((predecessorsFrom code1418 vertices1418 edges1418).toList == adj1418.toList) = true := Eq.refl true

private theorem adjChecked1418 : (letI := codeOrder code1418; indexedPredecessors code1418.graph) = adj1418 := by
  rw [← predecessorsFrom_eq, verticesChecked1418, beq_iff_eq.mp edgesChecked1418]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1418)

private theorem serial1418 : serialCode code1418 = [21, 288, 304, 562, 563] := Eq.refl [21, 288, 304, 562, 563]

private theorem decoded1418 : decodeKey 4 [21, 288, 304, 562, 563] = some code1418 := by
  rw [← serial1418]
  exact decodeKey_serial code1418 (by decide) (by decide +kernel)

private def code1419 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 0, 4].get⟩

private def adj1419 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 7, 13], [3, 8], [2, 5], [6, 9], [2, 8], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1419 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 2), (3, 1), (7, 1), (4, 1), (5, 1), (8, 1), (9, 1), (10, 3), (9, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 2), (2, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 1), (9, 3), (8, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 2), (1, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (0, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (0, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (1, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 2), (6, 1), (4, 3), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 3), (9, 3), (4, 3), (8, 3), (3, 2), (2, 1), (7, 3), (3, 1), (6, 3), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1419 : Vector Nat 14 := #v[0, 72, 260, 132, 176, 104, 180, 56, 216, 240, 72, 26, 14, 48]

private theorem bfs1419 : bfsCheck 14 (adjData adj1419) (witnessData witness1419) = true := Eq.refl true

private theorem scores1419 : scoresCheck 14 6 (witnessData witness1419) scaled1419.toList = true := Eq.refl true

private theorem margin1419 : marginCheck 14 (adjData adj1419) scaled1419.toList = true := Eq.refl true

private def vertices1419 : Vector code1419.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1419.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1419.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1419.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1419.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1419.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1419.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1419.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1419.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1419.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1419.extra 4))⟩]

private def edges1419 : List (code1419.Vertex × code1419.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1419.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1419.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1419.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1419.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1419.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1419.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1419.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1419.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1419.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1419.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1419.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1419.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1419.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1419.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1419.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1419.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1419.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1419.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1419.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1419.extra 4))⟩, Sum.inl 3)]

private theorem increasing1419 : MostafaCompact.increasing (vertices1419.toList.map (vertexKey code1419)) = true := Eq.refl true

private theorem verticesChecked1419 : (letI := codeOrder code1419; vertexVector code1419.Vertex) = vertices1419 :=
  vertexVector_of_increasing code1419 vertices1419 increasing1419

private theorem edgesChecked1419 : ((orderedEdges code1419) == edges1419) = true := Eq.refl true

private theorem adjRaw1419 : ((predecessorsFrom code1419 vertices1419 edges1419).toList == adj1419.toList) = true := Eq.refl true

private theorem adjChecked1419 : (letI := codeOrder code1419; indexedPredecessors code1419.graph) = adj1419 := by
  rw [← predecessorsFrom_eq, verticesChecked1419, beq_iff_eq.mp edgesChecked1419]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1419)

private theorem serial1419 : serialCode code1419 = [21, 288, 305, 560, 564] := Eq.refl [21, 288, 305, 560, 564]

private theorem decoded1419 : decodeKey 4 [21, 288, 305, 560, 564] = some code1419 := by
  rw [← serial1419]
  exact decodeKey_serial code1419 (by decide) (by decide +kernel)

private def code1420 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 1, 3].get⟩

private def adj1420 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 9, 11], [7, 9, 13], [3, 8], [2, 5], [6, 10], [4, 5], [2, 8], [4, 12], [11, 13], [5, 12]]

private def witness1420 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (8, 1), (5, 1), (8, 1), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (7, 1), (8, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (6, 1), (7, 1), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (5, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (5, 1), (5, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 2), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (2, 1), (6, 1), (3, 1), (5, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 2), (1, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1420 : Vector Nat 14 := #v[0, 24, 88, 44, 48, 24, 60, 28, 72, 4, 80, 18, 4, 6]

private theorem bfs1420 : bfsCheck 14 (adjData adj1420) (witnessData witness1420) = true := Eq.refl true

private theorem scores1420 : scoresCheck 14 2 (witnessData witness1420) scaled1420.toList = true := Eq.refl true

private theorem margin1420 : marginCheck 14 (adjData adj1420) scaled1420.toList = true := Eq.refl true

private def vertices1420 : Vector code1420.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1420.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1420.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1420.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1420.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1420.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1420.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1420.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1420.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1420.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1420.extra 4))⟩]

private def edges1420 : List (code1420.Vertex × code1420.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1420.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1420.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1420.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1420.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1420.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1420.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1420.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1420.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1420.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1420.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1420.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1420.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1420.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1420.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1420.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1420.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1420.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1420.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1420.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1420.extra 4))⟩, Sum.inl 3)]

private theorem increasing1420 : MostafaCompact.increasing (vertices1420.toList.map (vertexKey code1420)) = true := Eq.refl true

private theorem verticesChecked1420 : (letI := codeOrder code1420; vertexVector code1420.Vertex) = vertices1420 :=
  vertexVector_of_increasing code1420 vertices1420 increasing1420

private theorem edgesChecked1420 : ((orderedEdges code1420) == edges1420) = true := Eq.refl true

private theorem adjRaw1420 : ((predecessorsFrom code1420 vertices1420 edges1420).toList == adj1420.toList) = true := Eq.refl true

private theorem adjChecked1420 : (letI := codeOrder code1420; indexedPredecessors code1420.graph) = adj1420 := by
  rw [← predecessorsFrom_eq, verticesChecked1420, beq_iff_eq.mp edgesChecked1420]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1420)

private theorem serial1420 : serialCode code1420 = [21, 288, 305, 561, 563] := Eq.refl [21, 288, 305, 561, 563]

private theorem decoded1420 : decodeKey 4 [21, 288, 305, 561, 563] = some code1420 := by
  rw [← serial1420]
  exact decodeKey_serial code1420 (by decide) (by decide +kernel)

private def code1421 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 2, 2].get⟩

private def adj1421 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 11], [1, 6], [2, 9, 12], [7, 10, 13], [3, 8], [2, 5], [6, 11], [4, 10], [5, 9], [2, 8], [4, 13], [5, 12]]

private def witness1421 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (8, 1), (9, 2), (5, 1), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (7, 1), (8, 2), (4, 1), (7, 1), (8, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (3, 1), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (3, 3), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 3), (0, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (2, 1), (5, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (1, 1), (4, 1), (5, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 2), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (1, 1), (0, 1), (4, 2), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 2), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (3, 2), (2, 1), (4, 2), (1, 1), (0, 1)]]

private def scaled1421 : Vector Nat 14 := #v[0, 72, 266, 132, 144, 72, 180, 86, 216, 32, 14, 240, 32, 14]

private theorem bfs1421 : bfsCheck 14 (adjData adj1421) (witnessData witness1421) = true := Eq.refl true

private theorem scores1421 : scoresCheck 14 6 (witnessData witness1421) scaled1421.toList = true := Eq.refl true

private theorem margin1421 : marginCheck 14 (adjData adj1421) scaled1421.toList = true := Eq.refl true

private def vertices1421 : Vector code1421.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1421.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1421.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1421.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1421.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1421.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1421.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1421.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1421.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1421.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1421.extra 4))⟩]

private def edges1421 : List (code1421.Vertex × code1421.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1421.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1421.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1421.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1421.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1421.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1421.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1421.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1421.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1421.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1421.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1421.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1421.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1421.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1421.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1421.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1421.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1421.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1421.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1421.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1421.extra 4))⟩, Sum.inl 3)]

private theorem increasing1421 : MostafaCompact.increasing (vertices1421.toList.map (vertexKey code1421)) = true := Eq.refl true

private theorem verticesChecked1421 : (letI := codeOrder code1421; vertexVector code1421.Vertex) = vertices1421 :=
  vertexVector_of_increasing code1421 vertices1421 increasing1421

private theorem edgesChecked1421 : ((orderedEdges code1421) == edges1421) = true := Eq.refl true

private theorem adjRaw1421 : ((predecessorsFrom code1421 vertices1421 edges1421).toList == adj1421.toList) = true := Eq.refl true

private theorem adjChecked1421 : (letI := codeOrder code1421; indexedPredecessors code1421.graph) = adj1421 := by
  rw [← predecessorsFrom_eq, verticesChecked1421, beq_iff_eq.mp edgesChecked1421]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1421)

private theorem serial1421 : serialCode code1421 = [21, 288, 305, 562, 562] := Eq.refl [21, 288, 305, 562, 562]

private theorem decoded1421 : decodeKey 4 [21, 288, 305, 562, 562] = some code1421 := by
  rw [← serial1421]
  exact decodeKey_serial code1421 (by decide) (by decide +kernel)

private def code1422 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 2, 0, 3].get⟩

private def adj1422 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 11], [4, 8, 13], [3, 9], [2, 8], [5, 7], [6, 10], [2, 9], [4, 12], [11, 13], [5, 12]]

private def witness1422 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (8, 1), (4, 1), (5, 1), (8, 1), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (7, 1), (3, 1), (4, 1), (7, 1), (8, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (6, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (5, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (2, 1), (6, 1), (4, 2), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1422 : Vector Nat 14 := #v[0, 24, 89, 44, 63, 27, 60, 14, 5, 72, 80, 17, 2, 5]

private theorem bfs1422 : bfsCheck 14 (adjData adj1422) (witnessData witness1422) = true := Eq.refl true

private theorem scores1422 : scoresCheck 14 2 (witnessData witness1422) scaled1422.toList = true := Eq.refl true

private theorem margin1422 : marginCheck 14 (adjData adj1422) scaled1422.toList = true := Eq.refl true

private def vertices1422 : Vector code1422.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1422.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1422.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1422.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1422.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1422.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1422.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1422.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1422.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1422.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1422.extra 4))⟩]

private def edges1422 : List (code1422.Vertex × code1422.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1422.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1422.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1422.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1422.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1422.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1422.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1422.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1422.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1422.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1422.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1422.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1422.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1422.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1422.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1422.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1422.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1422.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1422.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1422.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1422.extra 4))⟩, Sum.inl 3)]

private theorem increasing1422 : MostafaCompact.increasing (vertices1422.toList.map (vertexKey code1422)) = true := Eq.refl true

private theorem verticesChecked1422 : (letI := codeOrder code1422; vertexVector code1422.Vertex) = vertices1422 :=
  vertexVector_of_increasing code1422 vertices1422 increasing1422

private theorem edgesChecked1422 : ((orderedEdges code1422) == edges1422) = true := Eq.refl true

private theorem adjRaw1422 : ((predecessorsFrom code1422 vertices1422 edges1422).toList == adj1422.toList) = true := Eq.refl true

private theorem adjChecked1422 : (letI := codeOrder code1422; indexedPredecessors code1422.graph) = adj1422 := by
  rw [← predecessorsFrom_eq, verticesChecked1422, beq_iff_eq.mp edgesChecked1422]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1422)

private theorem serial1422 : serialCode code1422 = [21, 288, 306, 560, 563] := Eq.refl [21, 288, 306, 560, 563]

private theorem decoded1422 : decodeKey 4 [21, 288, 306, 560, 563] = some code1422 := by
  rw [← serial1422]
  exact decodeKey_serial code1422 (by decide) (by decide +kernel)

private def code1423 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 2, 1, 2].get⟩

private def adj1423 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 11], [1, 6], [2, 10, 12], [8, 10, 13], [3, 9], [2, 8], [5, 7], [6, 11], [4, 5], [2, 9], [4, 13], [5, 12]]

private def witness1423 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (9, 2), (3, 1), (7, 1), (8, 1), (4, 1), (8, 1), (5, 1), (8, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (8, 2), (2, 1), (6, 1), (7, 1), (3, 1), (7, 1), (4, 1), (7, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (7, 2), (1, 1), (5, 1), (6, 1), (2, 1), (6, 1), (3, 1), (6, 1), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (0, 1), (6, 2), (2, 1), (1, 1), (5, 2), (1, 1), (4, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (6, 2), (0, 1), (4, 1), (5, 1), (1, 1), (5, 1), (2, 1), (5, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (0, 1), (4, 1), (1, 1), (4, 1), (5, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (3, 2), (2, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1)]]

private def scaled1423 : Vector Nat 14 := #v[0, 24, 90, 44, 54, 12, 60, 22, 12, 72, 10, 80, 16, 4]

private theorem bfs1423 : bfsCheck 14 (adjData adj1423) (witnessData witness1423) = true := Eq.refl true

private theorem scores1423 : scoresCheck 14 2 (witnessData witness1423) scaled1423.toList = true := Eq.refl true

private theorem margin1423 : marginCheck 14 (adjData adj1423) scaled1423.toList = true := Eq.refl true

private def vertices1423 : Vector code1423.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1423.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1423.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1423.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1423.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1423.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1423.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1423.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1423.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1423.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1423.extra 4))⟩]

private def edges1423 : List (code1423.Vertex × code1423.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1423.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1423.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1423.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1423.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1423.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1423.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1423.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1423.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1423.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1423.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1423.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1423.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1423.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1423.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1423.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1423.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1423.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1423.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1423.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1423.extra 4))⟩, Sum.inl 3)]

private theorem increasing1423 : MostafaCompact.increasing (vertices1423.toList.map (vertexKey code1423)) = true := Eq.refl true

private theorem verticesChecked1423 : (letI := codeOrder code1423; vertexVector code1423.Vertex) = vertices1423 :=
  vertexVector_of_increasing code1423 vertices1423 increasing1423

private theorem edgesChecked1423 : ((orderedEdges code1423) == edges1423) = true := Eq.refl true

private theorem adjRaw1423 : ((predecessorsFrom code1423 vertices1423 edges1423).toList == adj1423.toList) = true := Eq.refl true

private theorem adjChecked1423 : (letI := codeOrder code1423; indexedPredecessors code1423.graph) = adj1423 := by
  rw [← predecessorsFrom_eq, verticesChecked1423, beq_iff_eq.mp edgesChecked1423]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1423)

private theorem serial1423 : serialCode code1423 = [21, 288, 306, 561, 562] := Eq.refl [21, 288, 306, 561, 562]

private theorem decoded1423 : decodeKey 4 [21, 288, 306, 561, 562] = some code1423 := by
  rw [← serial1423]
  exact decodeKey_serial code1423 (by decide) (by decide +kernel)

private def code1424 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 3, 0, 2].get⟩

private def adj1424 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 11], [1, 6], [2, 5, 12], [4, 9, 13], [3, 10], [2, 8], [7, 9], [5, 8], [6, 11], [2, 10], [4, 13], [5, 12]]

private def witness1424 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (8, 1), (9, 2), (4, 1), (5, 1), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (7, 1), (8, 2), (3, 1), (4, 1), (7, 1), (8, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (6, 1), (7, 2), (2, 1), (3, 1), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (5, 1), (3, 2), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (5, 1), (6, 2), (1, 1), (2, 1), (5, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 3)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 3), (3, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (1, 1), (6, 2), (2, 1), (1, 1), (0, 1), (5, 2), (4, 2), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (0, 1), (1, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 2), (5, 1), (3, 1), (4, 3), (3, 2), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 2), (1, 1), (6, 2), (4, 3), (3, 1), (2, 1), (5, 2), (4, 2), (1, 1), (0, 1)]]

private def scaled1424 : Vector Nat 14 := #v[0, 72, 276, 132, 170, 80, 180, 68, 32, 24, 216, 240, 26, 8]

private theorem bfs1424 : bfsCheck 14 (adjData adj1424) (witnessData witness1424) = true := Eq.refl true

private theorem scores1424 : scoresCheck 14 6 (witnessData witness1424) scaled1424.toList = true := Eq.refl true

private theorem margin1424 : marginCheck 14 (adjData adj1424) scaled1424.toList = true := Eq.refl true

private def vertices1424 : Vector code1424.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1424.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1424.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1424.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1424.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1424.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1424.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1424.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1424.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1424.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1424.extra 4))⟩]

private def edges1424 : List (code1424.Vertex × code1424.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1424.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1424.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1424.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1424.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1424.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1424.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1424.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1424.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1424.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1424.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1424.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1424.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1424.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1424.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1424.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1424.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1424.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1424.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1424.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1424.extra 4))⟩, Sum.inl 3)]

private theorem increasing1424 : MostafaCompact.increasing (vertices1424.toList.map (vertexKey code1424)) = true := Eq.refl true

private theorem verticesChecked1424 : (letI := codeOrder code1424; vertexVector code1424.Vertex) = vertices1424 :=
  vertexVector_of_increasing code1424 vertices1424 increasing1424

private theorem edgesChecked1424 : ((orderedEdges code1424) == edges1424) = true := Eq.refl true

private theorem adjRaw1424 : ((predecessorsFrom code1424 vertices1424 edges1424).toList == adj1424.toList) = true := Eq.refl true

private theorem adjChecked1424 : (letI := codeOrder code1424; indexedPredecessors code1424.graph) = adj1424 := by
  rw [← predecessorsFrom_eq, verticesChecked1424, beq_iff_eq.mp edgesChecked1424]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1424)

private theorem serial1424 : serialCode code1424 = [21, 288, 307, 560, 562] := Eq.refl [21, 288, 307, 560, 562]

private theorem decoded1424 : decodeKey 4 [21, 288, 307, 560, 562] = some code1424 := by
  rw [← serial1424]
  exact decodeKey_serial code1424 (by decide) (by decide +kernel)

private def code1425 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 3, 1, 1].get⟩

private def adj1425 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 12], [1, 6], [2, 11, 13], [9, 11, 13], [3, 10], [2, 8], [7, 9], [5, 8], [6, 12], [4, 5], [2, 10], [4, 5]]

private def witness1425 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (9, 2), (3, 1), (7, 1), (8, 1), (9, 1), (4, 1), (8, 1), (5, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (8, 2), (2, 1), (6, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (7, 2), (1, 1), (5, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 2), (4, 1), (2, 1), (3, 1), (3, 2), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 2), (0, 1), (6, 2), (3, 1), (2, 1), (1, 1), (5, 2), (1, 1), (4, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (6, 2), (0, 1), (4, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (5, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 1), (2, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 2), (1, 1), (6, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (3, 1), (3, 1), (2, 1), (4, 1), (0, 1), (3, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (3, 1), (3, 1), (2, 1), (4, 1), (2, 2), (3, 1), (0, 1)]]

private def scaled1425 : Vector Nat 14 := #v[0, 24, 92, 44, 47, 11, 60, 30, 18, 8, 72, 9, 80, 9]

private theorem bfs1425 : bfsCheck 14 (adjData adj1425) (witnessData witness1425) = true := Eq.refl true

private theorem scores1425 : scoresCheck 14 2 (witnessData witness1425) scaled1425.toList = true := Eq.refl true

private theorem margin1425 : marginCheck 14 (adjData adj1425) scaled1425.toList = true := Eq.refl true

private def vertices1425 : Vector code1425.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1425.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1425.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1425.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1425.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1425.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1425.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1425.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1425.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1425.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1425.extra 4))⟩]

private def edges1425 : List (code1425.Vertex × code1425.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1425.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1425.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1425.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1425.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1425.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1425.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1425.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1425.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1425.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1425.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1425.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1425.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1425.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1425.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1425.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1425.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1425.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1425.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1425.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1425.extra 4))⟩, Sum.inl 3)]

private theorem increasing1425 : MostafaCompact.increasing (vertices1425.toList.map (vertexKey code1425)) = true := Eq.refl true

private theorem verticesChecked1425 : (letI := codeOrder code1425; vertexVector code1425.Vertex) = vertices1425 :=
  vertexVector_of_increasing code1425 vertices1425 increasing1425

private theorem edgesChecked1425 : ((orderedEdges code1425) == edges1425) = true := Eq.refl true

private theorem adjRaw1425 : ((predecessorsFrom code1425 vertices1425 edges1425).toList == adj1425.toList) = true := Eq.refl true

private theorem adjChecked1425 : (letI := codeOrder code1425; indexedPredecessors code1425.graph) = adj1425 := by
  rw [← predecessorsFrom_eq, verticesChecked1425, beq_iff_eq.mp edgesChecked1425]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1425)

private theorem serial1425 : serialCode code1425 = [21, 288, 307, 561, 561] := Eq.refl [21, 288, 307, 561, 561]

private theorem decoded1425 : decodeKey 4 [21, 288, 307, 561, 561] = some code1425 := by
  rw [← serial1425]
  exact decodeKey_serial code1425 (by decide) (by decide +kernel)

private def code1426 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 1, 0, 3].get⟩

private def adj1426 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 11], [2, 4], [4, 8, 13], [3, 9], [2, 6], [7, 10], [2, 9], [4, 12], [11, 13], [6, 12]]

private def witness1426 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (5, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (4, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (2, 1), (6, 1), (3, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (2, 1), (3, 1), (2, 1), (7, 2), (3, 1), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1426 : Vector Nat 14 := #v[0, 24, 86, 44, 33, 35, 33, 60, 35, 72, 80, 11, 2, 11]

private theorem bfs1426 : bfsCheck 14 (adjData adj1426) (witnessData witness1426) = true := Eq.refl true

private theorem scores1426 : scoresCheck 14 2 (witnessData witness1426) scaled1426.toList = true := Eq.refl true

private theorem margin1426 : marginCheck 14 (adjData adj1426) scaled1426.toList = true := Eq.refl true

private def vertices1426 : Vector code1426.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1426.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1426.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1426.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1426.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1426.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1426.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1426.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1426.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1426.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1426.extra 4))⟩]

private def edges1426 : List (code1426.Vertex × code1426.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1426.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1426.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1426.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1426.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1426.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1426.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1426.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1426.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1426.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1426.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1426.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1426.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1426.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1426.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1426.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1426.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1426.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1426.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1426.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1426.extra 4))⟩, Sum.inl 3)]

private theorem increasing1426 : MostafaCompact.increasing (vertices1426.toList.map (vertexKey code1426)) = true := Eq.refl true

private theorem verticesChecked1426 : (letI := codeOrder code1426; vertexVector code1426.Vertex) = vertices1426 :=
  vertexVector_of_increasing code1426 vertices1426 increasing1426

private theorem edgesChecked1426 : ((orderedEdges code1426) == edges1426) = true := Eq.refl true

private theorem adjRaw1426 : ((predecessorsFrom code1426 vertices1426 edges1426).toList == adj1426.toList) = true := Eq.refl true

private theorem adjChecked1426 : (letI := codeOrder code1426; indexedPredecessors code1426.graph) = adj1426 := by
  rw [← predecessorsFrom_eq, verticesChecked1426, beq_iff_eq.mp edgesChecked1426]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1426)

private theorem serial1426 : serialCode code1426 = [21, 289, 305, 560, 563] := Eq.refl [21, 289, 305, 560, 563]

private theorem decoded1426 : decodeKey 4 [21, 289, 305, 560, 563] = some code1426 := by
  rw [← serial1426]
  exact decodeKey_serial code1426 (by decide) (by decide +kernel)

private def code1427 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 1, 1, 2].get⟩

private def adj1427 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 10, 12], [2, 4], [8, 10, 13], [3, 9], [2, 6], [7, 11], [4, 6], [2, 9], [4, 13], [6, 12]]

private def witness1427 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (9, 2), (5, 1), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (8, 2), (4, 1), (8, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (7, 2), (3, 1), (7, 1), (7, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 2), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (3, 2), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (3, 2), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (6, 2), (2, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 2), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (5, 1), (5, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (0, 1), (4, 2), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (0, 1), (4, 1), (4, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (2, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1)]]

private def scaled1427 : Vector Nat 14 := #v[0, 24, 88, 44, 30, 36, 30, 60, 36, 72, 4, 80, 4, 4]

private theorem bfs1427 : bfsCheck 14 (adjData adj1427) (witnessData witness1427) = true := Eq.refl true

private theorem scores1427 : scoresCheck 14 2 (witnessData witness1427) scaled1427.toList = true := Eq.refl true

private theorem margin1427 : marginCheck 14 (adjData adj1427) scaled1427.toList = true := Eq.refl true

private def vertices1427 : Vector code1427.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1427.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1427.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1427.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1427.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1427.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1427.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1427.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1427.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1427.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1427.extra 4))⟩]

private def edges1427 : List (code1427.Vertex × code1427.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1427.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1427.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1427.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1427.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1427.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1427.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1427.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1427.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1427.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1427.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1427.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1427.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1427.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1427.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1427.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1427.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1427.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1427.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1427.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1427.extra 4))⟩, Sum.inl 3)]

private theorem increasing1427 : MostafaCompact.increasing (vertices1427.toList.map (vertexKey code1427)) = true := Eq.refl true

private theorem verticesChecked1427 : (letI := codeOrder code1427; vertexVector code1427.Vertex) = vertices1427 :=
  vertexVector_of_increasing code1427 vertices1427 increasing1427

private theorem edgesChecked1427 : ((orderedEdges code1427) == edges1427) = true := Eq.refl true

private theorem adjRaw1427 : ((predecessorsFrom code1427 vertices1427 edges1427).toList == adj1427.toList) = true := Eq.refl true

private theorem adjChecked1427 : (letI := codeOrder code1427; indexedPredecessors code1427.graph) = adj1427 := by
  rw [← predecessorsFrom_eq, verticesChecked1427, beq_iff_eq.mp edgesChecked1427]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1427)

private theorem serial1427 : serialCode code1427 = [21, 289, 305, 561, 562] := Eq.refl [21, 289, 305, 561, 562]

private theorem decoded1427 : decodeKey 4 [21, 289, 305, 561, 562] = some code1427 := by
  rw [← serial1427]
  exact decodeKey_serial code1427 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1416).take 12 = [[21, 288, 304, 560, 565], [21, 288, 304, 561, 564], [21, 288, 304, 562, 563], [21, 288, 305, 560, 564], [21, 288, 305, 561, 563], [21, 288, 305, 562, 562], [21, 288, 306, 560, 563], [21, 288, 306, 561, 562], [21, 288, 307, 560, 562], [21, 288, 307, 561, 561], [21, 289, 305, 560, 563], [21, 289, 305, 561, 562]] :=
  Eq.refl [[21, 288, 304, 560, 565], [21, 288, 304, 561, 564], [21, 288, 304, 562, 563], [21, 288, 305, 560, 564], [21, 288, 305, 561, 563], [21, 288, 305, 562, 562], [21, 288, 306, 560, 563], [21, 288, 306, 561, 562], [21, 288, 307, 560, 562], [21, 288, 307, 561, 561], [21, 289, 305, 560, 563], [21, 289, 305, 561, 562]]

theorem slice1416 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1416 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1416 (MostafaFinal.strict_of_compact code1416 adj1416 witness1416
    scaled1416 2 adjChecked1416.symm bfs1416 scores1416 margin1416)
  (scoresOn_cons decoded1417 (MostafaFinal.strict_of_compact code1417 adj1417 witness1417
    scaled1417 2 adjChecked1417.symm bfs1417 scores1417 margin1417)
  (scoresOn_cons decoded1418 (MostafaFinal.strict_of_compact code1418 adj1418 witness1418
    scaled1418 2 adjChecked1418.symm bfs1418 scores1418 margin1418)
  (scoresOn_cons decoded1419 (MostafaFinal.strict_of_compact code1419 adj1419 witness1419
    scaled1419 6 adjChecked1419.symm bfs1419 scores1419 margin1419)
  (scoresOn_cons decoded1420 (MostafaFinal.strict_of_compact code1420 adj1420 witness1420
    scaled1420 2 adjChecked1420.symm bfs1420 scores1420 margin1420)
  (scoresOn_cons decoded1421 (MostafaFinal.strict_of_compact code1421 adj1421 witness1421
    scaled1421 6 adjChecked1421.symm bfs1421 scores1421 margin1421)
  (scoresOn_cons decoded1422 (MostafaFinal.strict_of_compact code1422 adj1422 witness1422
    scaled1422 2 adjChecked1422.symm bfs1422 scores1422 margin1422)
  (scoresOn_cons decoded1423 (MostafaFinal.strict_of_compact code1423 adj1423 witness1423
    scaled1423 2 adjChecked1423.symm bfs1423 scores1423 margin1423)
  (scoresOn_cons decoded1424 (MostafaFinal.strict_of_compact code1424 adj1424 witness1424
    scaled1424 6 adjChecked1424.symm bfs1424 scores1424 margin1424)
  (scoresOn_cons decoded1425 (MostafaFinal.strict_of_compact code1425 adj1425 witness1425
    scaled1425 2 adjChecked1425.symm bfs1425 scores1425 margin1425)
  (scoresOn_cons decoded1426 (MostafaFinal.strict_of_compact code1426 adj1426 witness1426
    scaled1426 2 adjChecked1426.symm bfs1426 scores1426 margin1426)
  (scoresOn_cons decoded1427 (MostafaFinal.strict_of_compact code1427 adj1427 witness1427
    scaled1427 2 adjChecked1427.symm bfs1427 scores1427 margin1427)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1416N12
