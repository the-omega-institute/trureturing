/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1440N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1440 through 1451. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1440N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1440 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 0, 1, 2].get⟩

private def adj1440 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 13], [1, 6], [2, 8, 10], [2, 8, 11], [3, 7], [6, 9], [4, 5], [7, 12], [4, 11], [5, 10], [9, 13], [2, 12]]

private def witness1440 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (9, 1), (3, 1), (4, 1), (10, 2), (5, 1), (10, 1), (10, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (8, 1), (2, 1), (3, 1), (9, 2), (4, 1), (9, 1), (9, 1), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (1, 1), (5, 1), (4, 1), (2, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (7, 1), (1, 1), (2, 1), (8, 2), (3, 1), (8, 1), (8, 1), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (2, 2), (6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 2), (0, 1), (6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (6, 1), (0, 1), (1, 1), (7, 2), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (1, 1), (0, 1), (6, 2), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (2, 2), (8, 2), (1, 1), (1, 1), (7, 2), (6, 2), (0, 1), (5, 2), (2, 1), (2, 1), (4, 2), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (5, 2), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (2, 1), (7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (2, 1), (1, 1), (7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (3, 2), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled1440 : Vector Nat 14 := #v[0, 24, 81, 44, 29, 29, 60, 72, 1, 80, 2, 2, 84, 84]

private theorem bfs1440 : bfsCheck 14 (adjData adj1440) (witnessData witness1440) = true := Eq.refl true

private theorem scores1440 : scoresCheck 14 2 (witnessData witness1440) scaled1440.toList = true := Eq.refl true

private theorem margin1440 : marginCheck 14 (adjData adj1440) scaled1440.toList = true := Eq.refl true

private def vertices1440 : Vector code1440.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1440.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1440.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1440.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1440.extra 0))⟩]

private def edges1440 : List (code1440.Vertex × code1440.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1440.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1440.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1440.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1440.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1440.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1440.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1440.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1440.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1440.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1440.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1440.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1440.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1440.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1440.extra 4))⟩, Sum.inl 3)]

private theorem increasing1440 : MostafaCompact.increasing (vertices1440.toList.map (vertexKey code1440)) = true := Eq.refl true

private theorem verticesChecked1440 : (letI := codeOrder code1440; vertexVector code1440.Vertex) = vertices1440 :=
  vertexVector_of_increasing code1440 vertices1440 increasing1440

private theorem edgesChecked1440 : ((orderedEdges code1440) == edges1440) = true := Eq.refl true

private theorem adjRaw1440 : ((predecessorsFrom code1440 vertices1440 edges1440).toList == adj1440.toList) = true := Eq.refl true

private theorem adjChecked1440 : (letI := codeOrder code1440; indexedPredecessors code1440.graph) = adj1440 := by
  rw [← predecessorsFrom_eq, verticesChecked1440, beq_iff_eq.mp edgesChecked1440]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1440)

private theorem serial1440 : serialCode code1440 = [23, 288, 304, 561, 562] := Eq.refl [23, 288, 304, 561, 562]

private theorem decoded1440 : decodeKey 4 [23, 288, 304, 561, 562] = some code1440 := by
  rw [← serial1440]
  exact decodeKey_serial code1440 (by decide) (by decide +kernel)

private def code1441 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 1, 0, 2].get⟩

private def adj1441 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 13], [1, 6], [2, 5, 10], [4, 7, 11], [3, 8], [2, 5], [6, 9], [8, 12], [4, 11], [5, 10], [9, 13], [2, 12]]

private def witness1441 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (10, 2), (3, 1), (9, 1), (4, 1), (5, 1), (10, 1), (11, 3), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (9, 2), (2, 1), (8, 1), (3, 1), (4, 1), (9, 1), (10, 3), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (2, 2), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 3), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (8, 2), (1, 1), (7, 1), (2, 1), (3, 1), (8, 1), (9, 3), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (1, 1), (6, 1), (2, 2), (5, 1), (4, 1), (1, 1), (2, 2), (3, 1), (2, 1)], #v[(10, 2), (9, 2), (2, 2), (8, 2), (1, 1), (0, 1), (7, 2), (1, 1), (6, 2), (5, 2), (2, 2), (1, 1), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (7, 2), (0, 1), (6, 1), (1, 1), (2, 1), (7, 1), (8, 3), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 2), (1, 1), (6, 1), (0, 1), (5, 1), (4, 1), (3, 3), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (1, 1), (5, 1), (0, 1), (1, 1), (6, 1), (7, 3), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (1, 1), (0, 1), (5, 1), (6, 3), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (2, 2), (7, 1), (3, 3), (6, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(11, 3), (10, 3), (3, 3), (9, 3), (2, 2), (1, 1), (8, 3), (2, 1), (7, 3), (6, 3), (1, 1), (0, 1), (5, 3), (4, 3)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 3), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 2), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 3), (1, 1), (0, 1)]]

private def scaled1441 : Vector Nat 14 := #v[0, 72, 245, 132, 124, 52, 180, 45, 216, 240, 21, 5, 252, 252]

private theorem bfs1441 : bfsCheck 14 (adjData adj1441) (witnessData witness1441) = true := Eq.refl true

private theorem scores1441 : scoresCheck 14 6 (witnessData witness1441) scaled1441.toList = true := Eq.refl true

private theorem margin1441 : marginCheck 14 (adjData adj1441) scaled1441.toList = true := Eq.refl true

private def vertices1441 : Vector code1441.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1441.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1441.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1441.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1441.extra 0))⟩]

private def edges1441 : List (code1441.Vertex × code1441.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1441.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1441.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1441.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1441.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1441.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1441.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1441.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1441.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1441.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1441.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1441.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1441.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1441.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1441.extra 4))⟩, Sum.inl 3)]

private theorem increasing1441 : MostafaCompact.increasing (vertices1441.toList.map (vertexKey code1441)) = true := Eq.refl true

private theorem verticesChecked1441 : (letI := codeOrder code1441; vertexVector code1441.Vertex) = vertices1441 :=
  vertexVector_of_increasing code1441 vertices1441 increasing1441

private theorem edgesChecked1441 : ((orderedEdges code1441) == edges1441) = true := Eq.refl true

private theorem adjRaw1441 : ((predecessorsFrom code1441 vertices1441 edges1441).toList == adj1441.toList) = true := Eq.refl true

private theorem adjChecked1441 : (letI := codeOrder code1441; indexedPredecessors code1441.graph) = adj1441 := by
  rw [← predecessorsFrom_eq, verticesChecked1441, beq_iff_eq.mp edgesChecked1441]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1441)

private theorem serial1441 : serialCode code1441 = [23, 288, 305, 560, 562] := Eq.refl [23, 288, 305, 560, 562]

private theorem decoded1441 : decodeKey 4 [23, 288, 305, 560, 562] = some code1441 := by
  rw [← serial1441]
  exact decodeKey_serial code1441 (by decide) (by decide +kernel)

private def code1442 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 1, 1, 1].get⟩

private def adj1442 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 13], [1, 6], [2, 9, 11], [7, 9, 11], [3, 8], [2, 5], [6, 10], [4, 5], [8, 12], [4, 5], [10, 13], [2, 12]]

private def witness1442 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (10, 1), (3, 1), (9, 1), (4, 1), (10, 1), (5, 1), (10, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (9, 1), (2, 1), (8, 1), (3, 1), (9, 1), (4, 1), (9, 1), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (2, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (8, 1), (1, 1), (7, 1), (2, 1), (8, 1), (3, 1), (8, 1), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (2, 2), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (2, 2), (0, 1), (7, 1), (1, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (7, 1), (0, 1), (6, 1), (1, 1), (7, 1), (2, 1), (7, 1), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 1), (1, 1), (6, 1), (0, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (1, 1), (5, 1), (0, 1), (6, 1), (1, 1), (6, 1), (2, 1), (3, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (1, 1), (7, 1), (2, 1), (6, 1), (0, 1), (5, 1), (2, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (5, 1), (0, 1), (5, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (1, 1), (7, 1), (2, 1), (6, 1), (2, 2), (5, 1), (0, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled1442 : Vector Nat 14 := #v[0, 24, 82, 44, 37, 5, 60, 18, 72, 1, 80, 1, 84, 84]

private theorem bfs1442 : bfsCheck 14 (adjData adj1442) (witnessData witness1442) = true := Eq.refl true

private theorem scores1442 : scoresCheck 14 2 (witnessData witness1442) scaled1442.toList = true := Eq.refl true

private theorem margin1442 : marginCheck 14 (adjData adj1442) scaled1442.toList = true := Eq.refl true

private def vertices1442 : Vector code1442.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1442.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1442.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1442.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1442.extra 0))⟩]

private def edges1442 : List (code1442.Vertex × code1442.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1442.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1442.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1442.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1442.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1442.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1442.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1442.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1442.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1442.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1442.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1442.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1442.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1442.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1442.extra 4))⟩, Sum.inl 3)]

private theorem increasing1442 : MostafaCompact.increasing (vertices1442.toList.map (vertexKey code1442)) = true := Eq.refl true

private theorem verticesChecked1442 : (letI := codeOrder code1442; vertexVector code1442.Vertex) = vertices1442 :=
  vertexVector_of_increasing code1442 vertices1442 increasing1442

private theorem edgesChecked1442 : ((orderedEdges code1442) == edges1442) = true := Eq.refl true

private theorem adjRaw1442 : ((predecessorsFrom code1442 vertices1442 edges1442).toList == adj1442.toList) = true := Eq.refl true

private theorem adjChecked1442 : (letI := codeOrder code1442; indexedPredecessors code1442.graph) = adj1442 := by
  rw [← predecessorsFrom_eq, verticesChecked1442, beq_iff_eq.mp edgesChecked1442]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1442)

private theorem serial1442 : serialCode code1442 = [23, 288, 305, 561, 561] := Eq.refl [23, 288, 305, 561, 561]

private theorem decoded1442 : decodeKey 4 [23, 288, 305, 561, 561] = some code1442 := by
  rw [← serial1442]
  exact decodeKey_serial code1442 (by decide) (by decide +kernel)

private def code1443 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[8, 0, 0, 0, 2].get⟩

private def adj1443 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 13], [1, 6], [2, 5, 9], [2, 4, 10], [3, 7], [6, 8], [7, 11], [4, 10], [5, 9], [8, 12], [11, 13], [2, 12]]

private def witness1443 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (9, 1), (2, 1), (10, 1), (10, 1), (3, 1), (4, 1), (5, 1), (11, 1), (11, 1), (6, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (8, 1), (1, 1), (9, 1), (9, 1), (2, 1), (3, 1), (4, 1), (10, 1), (10, 1), (5, 1), (6, 1), (7, 1)], #v[(9, 1), (8, 1), (0, 1), (7, 1), (1, 1), (1, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (7, 1), (0, 1), (8, 1), (8, 1), (1, 1), (2, 1), (3, 1), (9, 1), (9, 1), (4, 1), (5, 1), (6, 1)], #v[(10, 1), (9, 1), (1, 1), (8, 1), (0, 1), (1, 1), (7, 1), (6, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 1), (2, 1)], #v[(10, 1), (9, 1), (1, 1), (8, 1), (1, 1), (0, 1), (7, 1), (6, 1), (5, 1), (2, 2), (1, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (6, 1), (1, 1), (7, 1), (7, 1), (0, 1), (1, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (2, 1), (6, 1), (6, 1), (1, 1), (0, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (3, 1)], #v[(11, 1), (10, 1), (2, 1), (9, 1), (1, 1), (2, 2), (8, 1), (7, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1)], #v[(11, 1), (10, 1), (2, 1), (9, 1), (2, 2), (1, 1), (8, 1), (7, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1443 : Vector Nat 14 := #v[0, 24, 72, 44, 21, 21, 60, 72, 80, 1, 1, 84, 84, 80]

private theorem bfs1443 : bfsCheck 14 (adjData adj1443) (witnessData witness1443) = true := Eq.refl true

private theorem scores1443 : scoresCheck 14 2 (witnessData witness1443) scaled1443.toList = true := Eq.refl true

private theorem margin1443 : marginCheck 14 (adjData adj1443) scaled1443.toList = true := Eq.refl true

private def vertices1443 : Vector code1443.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1443.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1443.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1443.extra 0))⟩]

private def edges1443 : List (code1443.Vertex × code1443.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1443.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1443.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1443.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1443.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1443.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1443.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1443.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1443.extra 0))⟩), (Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1443.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1443.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1443.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1443.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1443.extra 4))⟩, Sum.inl 3)]

private theorem increasing1443 : MostafaCompact.increasing (vertices1443.toList.map (vertexKey code1443)) = true := Eq.refl true

private theorem verticesChecked1443 : (letI := codeOrder code1443; vertexVector code1443.Vertex) = vertices1443 :=
  vertexVector_of_increasing code1443 vertices1443 increasing1443

private theorem edgesChecked1443 : ((orderedEdges code1443) == edges1443) = true := Eq.refl true

private theorem adjRaw1443 : ((predecessorsFrom code1443 vertices1443 edges1443).toList == adj1443.toList) = true := Eq.refl true

private theorem adjChecked1443 : (letI := codeOrder code1443; indexedPredecessors code1443.graph) = adj1443 := by
  rw [← predecessorsFrom_eq, verticesChecked1443, beq_iff_eq.mp edgesChecked1443]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1443)

private theorem serial1443 : serialCode code1443 = [24, 288, 304, 560, 562] := Eq.refl [24, 288, 304, 560, 562]

private theorem decoded1443 : decodeKey 4 [24, 288, 304, 560, 562] = some code1443 := by
  rw [← serial1443]
  exact decodeKey_serial code1443 (by decide) (by decide +kernel)

private def code1444 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[8, 0, 0, 1, 1].get⟩

private def adj1444 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 13], [1, 6], [2, 8, 10], [2, 8, 10], [3, 7], [6, 9], [4, 5], [7, 11], [4, 5], [9, 12], [11, 13], [2, 12]]

private def witness1444 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (9, 1), (2, 1), (10, 1), (10, 1), (3, 1), (4, 1), (11, 2), (5, 1), (11, 2), (6, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (8, 1), (1, 1), (9, 1), (9, 1), (2, 1), (3, 1), (10, 2), (4, 1), (10, 2), (5, 1), (6, 1), (7, 1)], #v[(9, 1), (8, 1), (0, 1), (7, 1), (1, 1), (1, 1), (6, 1), (5, 1), (2, 2), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (7, 1), (0, 1), (8, 1), (8, 1), (1, 1), (2, 1), (9, 2), (3, 1), (9, 2), (4, 1), (5, 1), (6, 1)], #v[(10, 1), (9, 1), (1, 1), (8, 1), (0, 1), (2, 3), (7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1)], #v[(10, 1), (9, 1), (1, 1), (8, 1), (2, 3), (0, 1), (7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (6, 1), (1, 1), (7, 1), (7, 1), (0, 1), (1, 1), (8, 2), (2, 1), (8, 2), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (2, 1), (6, 1), (6, 1), (1, 1), (0, 1), (7, 2), (1, 1), (7, 2), (2, 1), (3, 1), (4, 1)], #v[(11, 2), (10, 2), (2, 2), (9, 2), (1, 1), (1, 1), (8, 2), (7, 2), (0, 1), (6, 2), (2, 2), (5, 2), (4, 2), (3, 2)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (5, 1), (2, 1), (1, 1), (6, 2), (0, 1), (6, 2), (1, 1), (2, 1), (3, 1)], #v[(11, 2), (10, 2), (2, 2), (9, 2), (1, 1), (1, 1), (8, 2), (7, 2), (2, 2), (6, 2), (0, 1), (5, 2), (4, 2), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (5, 2), (1, 1), (5, 2), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 2), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (5, 1), (4, 1), (3, 2), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1444 : Vector Nat 14 := #v[0, 72, 218, 132, 63, 63, 180, 216, 2, 240, 2, 252, 252, 240]

private theorem bfs1444 : bfsCheck 14 (adjData adj1444) (witnessData witness1444) = true := Eq.refl true

private theorem scores1444 : scoresCheck 14 6 (witnessData witness1444) scaled1444.toList = true := Eq.refl true

private theorem margin1444 : marginCheck 14 (adjData adj1444) scaled1444.toList = true := Eq.refl true

private def vertices1444 : Vector code1444.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1444.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1444.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1444.extra 0))⟩]

private def edges1444 : List (code1444.Vertex × code1444.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1444.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1444.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1444.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1444.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1444.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1444.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1444.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1444.extra 0))⟩), (Sum.inr ⟨0, (⟨7, by decide⟩ : Fin (code1444.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1444.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1444.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1444.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1444.extra 4))⟩, Sum.inl 3)]

private theorem increasing1444 : MostafaCompact.increasing (vertices1444.toList.map (vertexKey code1444)) = true := Eq.refl true

private theorem verticesChecked1444 : (letI := codeOrder code1444; vertexVector code1444.Vertex) = vertices1444 :=
  vertexVector_of_increasing code1444 vertices1444 increasing1444

private theorem edgesChecked1444 : ((orderedEdges code1444) == edges1444) = true := Eq.refl true

private theorem adjRaw1444 : ((predecessorsFrom code1444 vertices1444 edges1444).toList == adj1444.toList) = true := Eq.refl true

private theorem adjChecked1444 : (letI := codeOrder code1444; indexedPredecessors code1444.graph) = adj1444 := by
  rw [← predecessorsFrom_eq, verticesChecked1444, beq_iff_eq.mp edgesChecked1444]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1444)

private theorem serial1444 : serialCode code1444 = [24, 288, 304, 561, 561] := Eq.refl [24, 288, 304, 561, 561]

private theorem decoded1444 : decodeKey 4 [24, 288, 304, 561, 561] = some code1444 := by
  rw [← serial1444]
  exact decodeKey_serial code1444 (by decide) (by decide +kernel)

private def code1445 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 0, 11].get⟩

private def adj1445 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 3], [1, 3, 4], [1, 2, 14], [2, 5], [4, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1445 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(8, 2), (7, 2), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 1), (6, 1), (6, 1), (5, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (5, 1), (4, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1445 : Vector Nat 15 := #v[0, 26, 52, 52, 48, 44, 40, 36, 32, 30, 32, 36, 40, 44, 48]

private theorem bfs1445 : bfsCheck 15 (adjData adj1445) (witnessData witness1445) = true := Eq.refl true

private theorem scores1445 : scoresCheck 15 2 (witnessData witness1445) scaled1445.toList = true := Eq.refl true

private theorem margin1445 : marginCheck 15 (adjData adj1445) scaled1445.toList = true := Eq.refl true

private def vertices1445 : Vector code1445.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨10, by decide⟩ : Fin (code1445.extra 4))⟩]

private def edges1445 : List (code1445.Vertex × code1445.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1445.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1445.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1445.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1445.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1445.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1445.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1445.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1445.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1445.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1445.extra 4))⟩), (Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inr ⟨4, (⟨10, by decide⟩ : Fin (code1445.extra 4))⟩), (Sum.inr ⟨4, (⟨10, by decide⟩ : Fin (code1445.extra 4))⟩, Sum.inl 3)]

private theorem increasing1445 : MostafaCompact.increasing (vertices1445.toList.map (vertexKey code1445)) = true := Eq.refl true

private theorem verticesChecked1445 : (letI := codeOrder code1445; vertexVector code1445.Vertex) = vertices1445 :=
  vertexVector_of_increasing code1445 vertices1445 increasing1445

private theorem edgesChecked1445 : ((orderedEdges code1445) == edges1445) = true := Eq.refl true

private theorem adjRaw1445 : ((predecessorsFrom code1445 vertices1445 edges1445).toList == adj1445.toList) = true := Eq.refl true

private theorem adjChecked1445 : (letI := codeOrder code1445; indexedPredecessors code1445.graph) = adj1445 := by
  rw [← predecessorsFrom_eq, verticesChecked1445, beq_iff_eq.mp edgesChecked1445]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1445)

private theorem serial1445 : serialCode code1445 = [16, 288, 304, 560, 571] := Eq.refl [16, 288, 304, 560, 571]

private theorem decoded1445 : decodeKey 4 [16, 288, 304, 560, 571] = some code1445 := by
  rw [← serial1445]
  exact decodeKey_serial code1445 (by decide) (by decide +kernel)

private def code1446 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 1, 10].get⟩

private def adj1446 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 3], [1, 4, 5], [1, 4, 14], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1446 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(6, 1), (5, 1), (4, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 1), (6, 1), (6, 1), (5, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (3, 1), (4, 1), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1446 : Vector Nat 15 := #v[0, 41, 52, 52, 15, 46, 42, 38, 34, 30, 30, 34, 38, 42, 46]

private theorem bfs1446 : bfsCheck 15 (adjData adj1446) (witnessData witness1446) = true := Eq.refl true

private theorem scores1446 : scoresCheck 15 2 (witnessData witness1446) scaled1446.toList = true := Eq.refl true

private theorem margin1446 : marginCheck 15 (adjData adj1446) scaled1446.toList = true := Eq.refl true

private def vertices1446 : Vector code1446.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1446.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1446.extra 4))⟩]

private def edges1446 : List (code1446.Vertex × code1446.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1446.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1446.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1446.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1446.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1446.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1446.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1446.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1446.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1446.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1446.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1446.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1446.extra 4))⟩), (Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1446.extra 4))⟩, Sum.inl 3)]

private theorem increasing1446 : MostafaCompact.increasing (vertices1446.toList.map (vertexKey code1446)) = true := Eq.refl true

private theorem verticesChecked1446 : (letI := codeOrder code1446; vertexVector code1446.Vertex) = vertices1446 :=
  vertexVector_of_increasing code1446 vertices1446 increasing1446

private theorem edgesChecked1446 : ((orderedEdges code1446) == edges1446) = true := Eq.refl true

private theorem adjRaw1446 : ((predecessorsFrom code1446 vertices1446 edges1446).toList == adj1446.toList) = true := Eq.refl true

private theorem adjChecked1446 : (letI := codeOrder code1446; indexedPredecessors code1446.graph) = adj1446 := by
  rw [← predecessorsFrom_eq, verticesChecked1446, beq_iff_eq.mp edgesChecked1446]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1446)

private theorem serial1446 : serialCode code1446 = [16, 288, 304, 561, 570] := Eq.refl [16, 288, 304, 561, 570]

private theorem decoded1446 : decodeKey 4 [16, 288, 304, 561, 570] = some code1446 := by
  rw [← serial1446]
  exact decodeKey_serial code1446 (by decide) (by decide +kernel)

private def code1447 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 2, 9].get⟩

private def adj1447 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 5, 14], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1447 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (4, 1), (6, 2), (5, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (6, 2), (4, 1), (6, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1447 : Vector Nat 15 := #v[0, 51, 56, 56, 10, 10, 46, 40, 34, 28, 25, 28, 34, 40, 46]

private theorem bfs1447 : bfsCheck 15 (adjData adj1447) (witnessData witness1447) = true := Eq.refl true

private theorem scores1447 : scoresCheck 15 2 (witnessData witness1447) scaled1447.toList = true := Eq.refl true

private theorem margin1447 : marginCheck 15 (adjData adj1447) scaled1447.toList = true := Eq.refl true

private def vertices1447 : Vector code1447.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1447.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1447.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1447.extra 4))⟩]

private def edges1447 : List (code1447.Vertex × code1447.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1447.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1447.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1447.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1447.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1447.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1447.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1447.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1447.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1447.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1447.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1447.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1447.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1447.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1447.extra 4))⟩, Sum.inl 3)]

private theorem increasing1447 : MostafaCompact.increasing (vertices1447.toList.map (vertexKey code1447)) = true := Eq.refl true

private theorem verticesChecked1447 : (letI := codeOrder code1447; vertexVector code1447.Vertex) = vertices1447 :=
  vertexVector_of_increasing code1447 vertices1447 increasing1447

private theorem edgesChecked1447 : ((orderedEdges code1447) == edges1447) = true := Eq.refl true

private theorem adjRaw1447 : ((predecessorsFrom code1447 vertices1447 edges1447).toList == adj1447.toList) = true := Eq.refl true

private theorem adjChecked1447 : (letI := codeOrder code1447; indexedPredecessors code1447.graph) = adj1447 := by
  rw [← predecessorsFrom_eq, verticesChecked1447, beq_iff_eq.mp edgesChecked1447]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1447)

private theorem serial1447 : serialCode code1447 = [16, 288, 304, 562, 569] := Eq.refl [16, 288, 304, 562, 569]

private theorem decoded1447 : decodeKey 4 [16, 288, 304, 562, 569] = some code1447 := by
  rw [← serial1447]
  exact decodeKey_serial code1447 (by decide) (by decide +kernel)

private def code1448 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 3, 8].get⟩

private def adj1448 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 6, 14], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1448 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 1), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (5, 1), (4, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 2), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1448 : Vector Nat 15 := #v[0, 54, 62, 62, 16, 10, 16, 44, 36, 28, 22, 22, 28, 36, 44]

private theorem bfs1448 : bfsCheck 15 (adjData adj1448) (witnessData witness1448) = true := Eq.refl true

private theorem scores1448 : scoresCheck 15 2 (witnessData witness1448) scaled1448.toList = true := Eq.refl true

private theorem margin1448 : marginCheck 15 (adjData adj1448) scaled1448.toList = true := Eq.refl true

private def vertices1448 : Vector code1448.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1448.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1448.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1448.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1448.extra 4))⟩]

private def edges1448 : List (code1448.Vertex × code1448.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1448.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1448.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1448.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1448.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1448.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1448.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1448.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1448.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1448.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1448.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1448.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1448.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1448.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1448.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1448.extra 4))⟩, Sum.inl 3)]

private theorem increasing1448 : MostafaCompact.increasing (vertices1448.toList.map (vertexKey code1448)) = true := Eq.refl true

private theorem verticesChecked1448 : (letI := codeOrder code1448; vertexVector code1448.Vertex) = vertices1448 :=
  vertexVector_of_increasing code1448 vertices1448 increasing1448

private theorem edgesChecked1448 : ((orderedEdges code1448) == edges1448) = true := Eq.refl true

private theorem adjRaw1448 : ((predecessorsFrom code1448 vertices1448 edges1448).toList == adj1448.toList) = true := Eq.refl true

private theorem adjChecked1448 : (letI := codeOrder code1448; indexedPredecessors code1448.graph) = adj1448 := by
  rw [← predecessorsFrom_eq, verticesChecked1448, beq_iff_eq.mp edgesChecked1448]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1448)

private theorem serial1448 : serialCode code1448 = [16, 288, 304, 563, 568] := Eq.refl [16, 288, 304, 563, 568]

private theorem decoded1448 : decodeKey 4 [16, 288, 304, 563, 568] = some code1448 := by
  rw [← serial1448]
  exact decodeKey_serial code1448 (by decide) (by decide +kernel)

private def code1449 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 4, 7].get⟩

private def adj1449 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 3], [1, 4, 8], [1, 7, 14], [2, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1449 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (3, 1), (6, 2), (6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1449 : Vector Nat 15 := #v[0, 56, 66, 66, 22, 12, 12, 22, 41, 31, 22, 18, 22, 31, 41]

private theorem bfs1449 : bfsCheck 15 (adjData adj1449) (witnessData witness1449) = true := Eq.refl true

private theorem scores1449 : scoresCheck 15 2 (witnessData witness1449) scaled1449.toList = true := Eq.refl true

private theorem margin1449 : marginCheck 15 (adjData adj1449) scaled1449.toList = true := Eq.refl true

private def vertices1449 : Vector code1449.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1449.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1449.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1449.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1449.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1449.extra 4))⟩]

private def edges1449 : List (code1449.Vertex × code1449.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1449.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1449.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1449.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1449.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1449.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1449.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1449.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1449.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1449.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1449.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1449.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1449.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1449.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1449.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1449.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1449.extra 4))⟩, Sum.inl 3)]

private theorem increasing1449 : MostafaCompact.increasing (vertices1449.toList.map (vertexKey code1449)) = true := Eq.refl true

private theorem verticesChecked1449 : (letI := codeOrder code1449; vertexVector code1449.Vertex) = vertices1449 :=
  vertexVector_of_increasing code1449 vertices1449 increasing1449

private theorem edgesChecked1449 : ((orderedEdges code1449) == edges1449) = true := Eq.refl true

private theorem adjRaw1449 : ((predecessorsFrom code1449 vertices1449 edges1449).toList == adj1449.toList) = true := Eq.refl true

private theorem adjChecked1449 : (letI := codeOrder code1449; indexedPredecessors code1449.graph) = adj1449 := by
  rw [← predecessorsFrom_eq, verticesChecked1449, beq_iff_eq.mp edgesChecked1449]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1449)

private theorem serial1449 : serialCode code1449 = [16, 288, 304, 564, 567] := Eq.refl [16, 288, 304, 564, 567]

private theorem decoded1449 : decodeKey 4 [16, 288, 304, 564, 567] = some code1449 := by
  rw [← serial1449]
  exact decodeKey_serial code1449 (by decide) (by decide +kernel)

private def code1450 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 5, 6].get⟩

private def adj1450 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 3], [1, 4, 9], [1, 8, 14], [2, 5], [4, 6], [5, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1450 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1450 : Vector Nat 15 := #v[0, 57, 68, 68, 30, 18, 13, 18, 30, 36, 24, 16, 16, 24, 36]

private theorem bfs1450 : bfsCheck 15 (adjData adj1450) (witnessData witness1450) = true := Eq.refl true

private theorem scores1450 : scoresCheck 15 2 (witnessData witness1450) scaled1450.toList = true := Eq.refl true

private theorem margin1450 : marginCheck 15 (adjData adj1450) scaled1450.toList = true := Eq.refl true

private def vertices1450 : Vector code1450.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1450.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1450.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1450.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1450.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1450.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1450.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1450.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1450.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1450.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1450.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1450.extra 4))⟩]

private def edges1450 : List (code1450.Vertex × code1450.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1450.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1450.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1450.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1450.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1450.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1450.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1450.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1450.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1450.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1450.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1450.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1450.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1450.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1450.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1450.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1450.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1450.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1450.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1450.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1450.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1450.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1450.extra 4))⟩, Sum.inl 3)]

private theorem increasing1450 : MostafaCompact.increasing (vertices1450.toList.map (vertexKey code1450)) = true := Eq.refl true

private theorem verticesChecked1450 : (letI := codeOrder code1450; vertexVector code1450.Vertex) = vertices1450 :=
  vertexVector_of_increasing code1450 vertices1450 increasing1450

private theorem edgesChecked1450 : ((orderedEdges code1450) == edges1450) = true := Eq.refl true

private theorem adjRaw1450 : ((predecessorsFrom code1450 vertices1450 edges1450).toList == adj1450.toList) = true := Eq.refl true

private theorem adjChecked1450 : (letI := codeOrder code1450; indexedPredecessors code1450.graph) = adj1450 := by
  rw [← predecessorsFrom_eq, verticesChecked1450, beq_iff_eq.mp edgesChecked1450]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1450)

private theorem serial1450 : serialCode code1450 = [16, 288, 304, 565, 566] := Eq.refl [16, 288, 304, 565, 566]

private theorem decoded1450 : decodeKey 4 [16, 288, 304, 565, 566] = some code1450 := by
  rw [← serial1450]
  exact decodeKey_serial code1450 (by decide) (by decide +kernel)

private def code1451 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 0, 10].get⟩

private def adj1451 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 4, 14], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1451 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2), (6, 2), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (6, 2), (7, 3), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2)], #v[(7, 1), (6, 1), (5, 1), (6, 2), (7, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(8, 3), (7, 3), (6, 2), (5, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1451 : Vector Nat 15 := #v[0, 95, 201, 180, 34, 149, 131, 113, 95, 79, 77, 91, 109, 127, 145]

private theorem bfs1451 : bfsCheck 15 (adjData adj1451) (witnessData witness1451) = true := Eq.refl true

private theorem scores1451 : scoresCheck 15 6 (witnessData witness1451) scaled1451.toList = true := Eq.refl true

private theorem margin1451 : marginCheck 15 (adjData adj1451) scaled1451.toList = true := Eq.refl true

private def vertices1451 : Vector code1451.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1451.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1451.extra 4))⟩]

private def edges1451 : List (code1451.Vertex × code1451.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1451.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1451.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1451.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1451.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1451.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1451.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1451.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1451.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1451.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1451.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1451.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1451.extra 4))⟩), (Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1451.extra 4))⟩, Sum.inl 3)]

private theorem increasing1451 : MostafaCompact.increasing (vertices1451.toList.map (vertexKey code1451)) = true := Eq.refl true

private theorem verticesChecked1451 : (letI := codeOrder code1451; vertexVector code1451.Vertex) = vertices1451 :=
  vertexVector_of_increasing code1451 vertices1451 increasing1451

private theorem edgesChecked1451 : ((orderedEdges code1451) == edges1451) = true := Eq.refl true

private theorem adjRaw1451 : ((predecessorsFrom code1451 vertices1451 edges1451).toList == adj1451.toList) = true := Eq.refl true

private theorem adjChecked1451 : (letI := codeOrder code1451; indexedPredecessors code1451.graph) = adj1451 := by
  rw [← predecessorsFrom_eq, verticesChecked1451, beq_iff_eq.mp edgesChecked1451]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1451)

private theorem serial1451 : serialCode code1451 = [16, 288, 305, 560, 570] := Eq.refl [16, 288, 305, 560, 570]

private theorem decoded1451 : decodeKey 4 [16, 288, 305, 560, 570] = some code1451 := by
  rw [← serial1451]
  exact decodeKey_serial code1451 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1440).take 12 = [[23, 288, 304, 561, 562], [23, 288, 305, 560, 562], [23, 288, 305, 561, 561], [24, 288, 304, 560, 562], [24, 288, 304, 561, 561], [16, 288, 304, 560, 571], [16, 288, 304, 561, 570], [16, 288, 304, 562, 569], [16, 288, 304, 563, 568], [16, 288, 304, 564, 567], [16, 288, 304, 565, 566], [16, 288, 305, 560, 570]] :=
  Eq.refl [[23, 288, 304, 561, 562], [23, 288, 305, 560, 562], [23, 288, 305, 561, 561], [24, 288, 304, 560, 562], [24, 288, 304, 561, 561], [16, 288, 304, 560, 571], [16, 288, 304, 561, 570], [16, 288, 304, 562, 569], [16, 288, 304, 563, 568], [16, 288, 304, 564, 567], [16, 288, 304, 565, 566], [16, 288, 305, 560, 570]]

theorem slice1440 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1440 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1440 (MostafaFinal.strict_of_compact code1440 adj1440 witness1440
    scaled1440 2 adjChecked1440.symm bfs1440 scores1440 margin1440)
  (scoresOn_cons decoded1441 (MostafaFinal.strict_of_compact code1441 adj1441 witness1441
    scaled1441 6 adjChecked1441.symm bfs1441 scores1441 margin1441)
  (scoresOn_cons decoded1442 (MostafaFinal.strict_of_compact code1442 adj1442 witness1442
    scaled1442 2 adjChecked1442.symm bfs1442 scores1442 margin1442)
  (scoresOn_cons decoded1443 (MostafaFinal.strict_of_compact code1443 adj1443 witness1443
    scaled1443 2 adjChecked1443.symm bfs1443 scores1443 margin1443)
  (scoresOn_cons decoded1444 (MostafaFinal.strict_of_compact code1444 adj1444 witness1444
    scaled1444 6 adjChecked1444.symm bfs1444 scores1444 margin1444)
  (scoresOn_cons decoded1445 (MostafaFinal.strict_of_compact code1445 adj1445 witness1445
    scaled1445 2 adjChecked1445.symm bfs1445 scores1445 margin1445)
  (scoresOn_cons decoded1446 (MostafaFinal.strict_of_compact code1446 adj1446 witness1446
    scaled1446 2 adjChecked1446.symm bfs1446 scores1446 margin1446)
  (scoresOn_cons decoded1447 (MostafaFinal.strict_of_compact code1447 adj1447 witness1447
    scaled1447 2 adjChecked1447.symm bfs1447 scores1447 margin1447)
  (scoresOn_cons decoded1448 (MostafaFinal.strict_of_compact code1448 adj1448 witness1448
    scaled1448 2 adjChecked1448.symm bfs1448 scores1448 margin1448)
  (scoresOn_cons decoded1449 (MostafaFinal.strict_of_compact code1449 adj1449 witness1449
    scaled1449 2 adjChecked1449.symm bfs1449 scores1449 margin1449)
  (scoresOn_cons decoded1450 (MostafaFinal.strict_of_compact code1450 adj1450 witness1450
    scaled1450 2 adjChecked1450.symm bfs1450 scores1450 margin1450)
  (scoresOn_cons decoded1451 (MostafaFinal.strict_of_compact code1451 adj1451 witness1451
    scaled1451 6 adjChecked1451.symm bfs1451 scores1451 margin1451)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1440N12
