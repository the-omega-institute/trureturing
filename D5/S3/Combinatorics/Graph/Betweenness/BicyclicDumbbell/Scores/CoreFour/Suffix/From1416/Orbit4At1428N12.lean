/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1428N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1428 through 1439. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1428N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1428 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 2, 0, 2].get⟩

private def adj1428 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 6, 12], [2, 4], [4, 9, 13], [3, 10], [2, 9], [6, 8], [7, 11], [2, 10], [4, 13], [6, 12]]

private def witness1428 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (9, 2), (3, 1), (7, 1), (8, 1), (4, 1), (5, 1), (9, 1), (10, 3)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (8, 2), (2, 1), (6, 1), (7, 1), (3, 1), (4, 1), (8, 1), (9, 3)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (7, 2), (1, 1), (5, 1), (6, 1), (2, 1), (3, 1), (7, 1), (8, 3)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (1, 1), (5, 1), (3, 2), (2, 1), (4, 1), (3, 1), (1, 1), (2, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (2, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (0, 1), (6, 2), (2, 1), (1, 1), (5, 2), (4, 2), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 2), (0, 1), (4, 1), (5, 1), (1, 1), (2, 1), (6, 1), (7, 3)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 2), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 3), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (3, 2), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (0, 1), (1, 1), (5, 1), (6, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 2), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 3)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (2, 2), (6, 1), (4, 3), (3, 2), (5, 1), (4, 1), (0, 1), (1, 1)], #v[(10, 3), (9, 3), (4, 3), (8, 3), (2, 2), (3, 2), (1, 1), (7, 3), (3, 1), (2, 1), (6, 3), (5, 3), (1, 1), (0, 1)]]

private def scaled1428 : Vector Nat 14 := #v[0, 72, 266, 132, 122, 138, 68, 180, 80, 54, 216, 240, 20, 8]

private theorem bfs1428 : bfsCheck 14 (adjData adj1428) (witnessData witness1428) = true := Eq.refl true

private theorem scores1428 : scoresCheck 14 6 (witnessData witness1428) scaled1428.toList = true := Eq.refl true

private theorem margin1428 : marginCheck 14 (adjData adj1428) scaled1428.toList = true := Eq.refl true

private def vertices1428 : Vector code1428.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1428.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1428.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1428.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1428.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1428.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1428.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1428.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1428.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1428.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1428.extra 4))⟩]

private def edges1428 : List (code1428.Vertex × code1428.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1428.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1428.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1428.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1428.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1428.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1428.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1428.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1428.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1428.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1428.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1428.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1428.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1428.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1428.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1428.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1428.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1428.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1428.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1428.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1428.extra 4))⟩, Sum.inl 3)]

private theorem increasing1428 : MostafaCompact.increasing (vertices1428.toList.map (vertexKey code1428)) = true := Eq.refl true

private theorem verticesChecked1428 : (letI := codeOrder code1428; vertexVector code1428.Vertex) = vertices1428 :=
  vertexVector_of_increasing code1428 vertices1428 increasing1428

private theorem edgesChecked1428 : ((orderedEdges code1428) == edges1428) = true := Eq.refl true

private theorem adjRaw1428 : ((predecessorsFrom code1428 vertices1428 edges1428).toList == adj1428.toList) = true := Eq.refl true

private theorem adjChecked1428 : (letI := codeOrder code1428; indexedPredecessors code1428.graph) = adj1428 := by
  rw [← predecessorsFrom_eq, verticesChecked1428, beq_iff_eq.mp edgesChecked1428]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1428)

private theorem serial1428 : serialCode code1428 = [21, 289, 306, 560, 562] := Eq.refl [21, 289, 306, 560, 562]

private theorem decoded1428 : decodeKey 4 [21, 289, 306, 560, 562] = some code1428 := by
  rw [← serial1428]
  exact decodeKey_serial code1428 (by decide) (by decide +kernel)

private def code1429 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 2, 1, 1].get⟩

private def adj1429 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 12], [1, 7], [5, 11, 13], [2, 4], [9, 11, 13], [3, 10], [2, 9], [6, 8], [7, 12], [4, 6], [2, 10], [4, 6]]

private def witness1429 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (9, 1), (3, 1), (7, 1), (8, 1), (4, 1), (9, 1), (5, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (8, 1), (2, 1), (6, 1), (7, 1), (3, 1), (8, 1), (4, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (7, 1), (1, 1), (5, 1), (6, 1), (2, 1), (7, 1), (3, 1), (7, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 2), (5, 1), (3, 1), (3, 2), (4, 1), (1, 1), (3, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (3, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 2), (3, 2), (0, 1), (6, 1), (2, 1), (1, 1), (5, 1), (1, 1), (4, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (0, 1), (4, 1), (5, 1), (1, 1), (6, 1), (2, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 2), (3, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (0, 1), (5, 1), (1, 1), (5, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (1, 1), (6, 1), (3, 1), (2, 1), (5, 1), (0, 1), (4, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (4, 1), (0, 1), (4, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (1, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 2), (4, 1), (0, 1)]]

private def scaled1429 : Vector Nat 14 := #v[0, 24, 90, 44, 35, 44, 11, 60, 30, 20, 72, 3, 80, 3]

private theorem bfs1429 : bfsCheck 14 (adjData adj1429) (witnessData witness1429) = true := Eq.refl true

private theorem scores1429 : scoresCheck 14 2 (witnessData witness1429) scaled1429.toList = true := Eq.refl true

private theorem margin1429 : marginCheck 14 (adjData adj1429) scaled1429.toList = true := Eq.refl true

private def vertices1429 : Vector code1429.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1429.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1429.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1429.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1429.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1429.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1429.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1429.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1429.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1429.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1429.extra 4))⟩]

private def edges1429 : List (code1429.Vertex × code1429.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1429.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1429.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1429.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1429.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1429.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1429.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1429.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1429.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1429.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1429.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1429.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1429.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1429.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1429.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1429.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1429.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1429.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1429.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1429.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1429.extra 4))⟩, Sum.inl 3)]

private theorem increasing1429 : MostafaCompact.increasing (vertices1429.toList.map (vertexKey code1429)) = true := Eq.refl true

private theorem verticesChecked1429 : (letI := codeOrder code1429; vertexVector code1429.Vertex) = vertices1429 :=
  vertexVector_of_increasing code1429 vertices1429 increasing1429

private theorem edgesChecked1429 : ((orderedEdges code1429) == edges1429) = true := Eq.refl true

private theorem adjRaw1429 : ((predecessorsFrom code1429 vertices1429 edges1429).toList == adj1429.toList) = true := Eq.refl true

private theorem adjChecked1429 : (letI := codeOrder code1429; indexedPredecessors code1429.graph) = adj1429 := by
  rw [← predecessorsFrom_eq, verticesChecked1429, beq_iff_eq.mp edgesChecked1429]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1429)

private theorem serial1429 : serialCode code1429 = [21, 289, 306, 561, 561] := Eq.refl [21, 289, 306, 561, 561]

private theorem decoded1429 : decodeKey 4 [21, 289, 306, 561, 561] = some code1429 := by
  rw [← serial1429]
  exact decodeKey_serial code1429 (by decide) (by decide +kernel)

private def code1430 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 0, 4].get⟩

private def adj1430 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 13], [1, 6], [2, 5, 9], [2, 4, 12], [3, 7], [6, 8], [7, 13], [4, 10], [9, 11], [10, 12], [5, 11], [2, 8]]

private def witness1430 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (5, 1), (9, 1), (10, 1), (10, 1), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (4, 1), (8, 1), (9, 1), (9, 1), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (3, 2), (7, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (3, 2), (2, 1), (7, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (1, 1), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1)]]

private def scaled1430 : Vector Nat 14 := #v[0, 24, 84, 44, 36, 36, 60, 72, 80, 20, 4, 4, 20, 84]

private theorem bfs1430 : bfsCheck 14 (adjData adj1430) (witnessData witness1430) = true := Eq.refl true

private theorem scores1430 : scoresCheck 14 2 (witnessData witness1430) scaled1430.toList = true := Eq.refl true

private theorem margin1430 : marginCheck 14 (adjData adj1430) scaled1430.toList = true := Eq.refl true

private def vertices1430 : Vector code1430.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1430.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1430.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1430.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1430.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1430.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1430.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1430.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1430.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1430.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1430.extra 0))⟩]

private def edges1430 : List (code1430.Vertex × code1430.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1430.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1430.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1430.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1430.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1430.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1430.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1430.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1430.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1430.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1430.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1430.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1430.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1430.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1430.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1430.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1430.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1430.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1430.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1430.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1430.extra 4))⟩, Sum.inl 3)]

private theorem increasing1430 : MostafaCompact.increasing (vertices1430.toList.map (vertexKey code1430)) = true := Eq.refl true

private theorem verticesChecked1430 : (letI := codeOrder code1430; vertexVector code1430.Vertex) = vertices1430 :=
  vertexVector_of_increasing code1430 vertices1430 increasing1430

private theorem edgesChecked1430 : ((orderedEdges code1430) == edges1430) = true := Eq.refl true

private theorem adjRaw1430 : ((predecessorsFrom code1430 vertices1430 edges1430).toList == adj1430.toList) = true := Eq.refl true

private theorem adjChecked1430 : (letI := codeOrder code1430; indexedPredecessors code1430.graph) = adj1430 := by
  rw [← predecessorsFrom_eq, verticesChecked1430, beq_iff_eq.mp edgesChecked1430]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1430)

private theorem serial1430 : serialCode code1430 = [22, 288, 304, 560, 564] := Eq.refl [22, 288, 304, 560, 564]

private theorem decoded1430 : decodeKey 4 [22, 288, 304, 560, 564] = some code1430 := by
  rw [← serial1430]
  exact decodeKey_serial code1430 (by decide) (by decide +kernel)

private def code1431 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 1, 3].get⟩

private def adj1431 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 13], [1, 6], [2, 8, 10], [2, 8, 12], [3, 7], [6, 9], [4, 5], [7, 13], [4, 11], [10, 12], [5, 11], [2, 9]]

private def witness1431 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (9, 2), (5, 1), (9, 1), (10, 2), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (8, 2), (4, 1), (8, 1), (9, 2), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 2), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (7, 2), (3, 1), (7, 1), (8, 2), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 2), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 3), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 2), (0, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 3), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (6, 2), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (5, 2), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (1, 1), (6, 2), (5, 2), (0, 1), (4, 2), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 2), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (3, 3), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 1), (2, 1), (7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (3, 3), (1, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]

private def scaled1431 : Vector Nat 14 := #v[0, 72, 259, 132, 109, 109, 180, 216, 7, 240, 35, 10, 35, 252]

private theorem bfs1431 : bfsCheck 14 (adjData adj1431) (witnessData witness1431) = true := Eq.refl true

private theorem scores1431 : scoresCheck 14 6 (witnessData witness1431) scaled1431.toList = true := Eq.refl true

private theorem margin1431 : marginCheck 14 (adjData adj1431) scaled1431.toList = true := Eq.refl true

private def vertices1431 : Vector code1431.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1431.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1431.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1431.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1431.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1431.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1431.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1431.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1431.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1431.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1431.extra 0))⟩]

private def edges1431 : List (code1431.Vertex × code1431.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1431.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1431.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1431.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1431.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1431.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1431.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1431.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1431.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1431.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1431.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1431.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1431.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1431.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1431.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1431.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1431.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1431.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1431.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1431.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1431.extra 4))⟩, Sum.inl 3)]

private theorem increasing1431 : MostafaCompact.increasing (vertices1431.toList.map (vertexKey code1431)) = true := Eq.refl true

private theorem verticesChecked1431 : (letI := codeOrder code1431; vertexVector code1431.Vertex) = vertices1431 :=
  vertexVector_of_increasing code1431 vertices1431 increasing1431

private theorem edgesChecked1431 : ((orderedEdges code1431) == edges1431) = true := Eq.refl true

private theorem adjRaw1431 : ((predecessorsFrom code1431 vertices1431 edges1431).toList == adj1431.toList) = true := Eq.refl true

private theorem adjChecked1431 : (letI := codeOrder code1431; indexedPredecessors code1431.graph) = adj1431 := by
  rw [← predecessorsFrom_eq, verticesChecked1431, beq_iff_eq.mp edgesChecked1431]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1431)

private theorem serial1431 : serialCode code1431 = [22, 288, 304, 561, 563] := Eq.refl [22, 288, 304, 561, 563]

private theorem decoded1431 : decodeKey 4 [22, 288, 304, 561, 563] = some code1431 := by
  rw [← serial1431]
  exact decodeKey_serial code1431 (by decide) (by decide +kernel)

private def code1432 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 2, 2].get⟩

private def adj1432 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 13], [1, 6], [2, 8, 11], [2, 9, 12], [3, 7], [6, 10], [4, 9], [5, 8], [7, 13], [4, 12], [5, 11], [2, 10]]

private def witness1432 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (9, 1), (9, 1), (5, 1), (9, 1), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (8, 1), (8, 1), (4, 1), (8, 1), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (7, 1), (7, 1), (3, 1), (7, 1), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 1), (5, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (6, 1), (6, 1), (2, 1), (6, 1), (6, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (5, 1), (5, 1), (1, 1), (5, 1), (5, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (1, 1), (6, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (0, 1), (4, 1), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (5, 1), (2, 1), (3, 2), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (1, 1), (6, 1), (5, 1), (3, 2), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (3, 1), (3, 1), (0, 1)]]

private def scaled1432 : Vector Nat 14 := #v[0, 24, 86, 44, 36, 36, 60, 72, 3, 3, 80, 3, 3, 84]

private theorem bfs1432 : bfsCheck 14 (adjData adj1432) (witnessData witness1432) = true := Eq.refl true

private theorem scores1432 : scoresCheck 14 2 (witnessData witness1432) scaled1432.toList = true := Eq.refl true

private theorem margin1432 : marginCheck 14 (adjData adj1432) scaled1432.toList = true := Eq.refl true

private def vertices1432 : Vector code1432.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1432.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1432.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1432.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1432.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1432.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1432.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1432.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1432.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1432.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1432.extra 0))⟩]

private def edges1432 : List (code1432.Vertex × code1432.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1432.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1432.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1432.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1432.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1432.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1432.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1432.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1432.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1432.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1432.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1432.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1432.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1432.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1432.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1432.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1432.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1432.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1432.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1432.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1432.extra 4))⟩, Sum.inl 3)]

private theorem increasing1432 : MostafaCompact.increasing (vertices1432.toList.map (vertexKey code1432)) = true := Eq.refl true

private theorem verticesChecked1432 : (letI := codeOrder code1432; vertexVector code1432.Vertex) = vertices1432 :=
  vertexVector_of_increasing code1432 vertices1432 increasing1432

private theorem edgesChecked1432 : ((orderedEdges code1432) == edges1432) = true := Eq.refl true

private theorem adjRaw1432 : ((predecessorsFrom code1432 vertices1432 edges1432).toList == adj1432.toList) = true := Eq.refl true

private theorem adjChecked1432 : (letI := codeOrder code1432; indexedPredecessors code1432.graph) = adj1432 := by
  rw [← predecessorsFrom_eq, verticesChecked1432, beq_iff_eq.mp edgesChecked1432]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1432)

private theorem serial1432 : serialCode code1432 = [22, 288, 304, 562, 562] := Eq.refl [22, 288, 304, 562, 562]

private theorem decoded1432 : decodeKey 4 [22, 288, 304, 562, 562] = some code1432 := by
  rw [← serial1432]
  exact decodeKey_serial code1432 (by decide) (by decide +kernel)

private def code1433 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 1, 0, 3].get⟩

private def adj1433 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 13], [1, 6], [2, 5, 10], [4, 7, 12], [3, 8], [2, 5], [6, 9], [8, 13], [4, 11], [10, 12], [5, 11], [2, 9]]

private def witness1433 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 2), (3, 1), (8, 1), (4, 1), (5, 1), (9, 1), (10, 1), (10, 2), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 2), (2, 1), (7, 1), (3, 1), (4, 1), (8, 1), (9, 1), (9, 2), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 2), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 2), (1, 1), (6, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 2), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (2, 2), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 1), (2, 1), (1, 1), (3, 2)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (0, 1), (5, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 2), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 2), (1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (3, 2), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (1, 1), (4, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 2), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (3, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (2, 1), (7, 1), (3, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 1), (1, 1), (7, 2), (2, 1), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (4, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 2), (0, 1)]]

private def scaled1433 : Vector Nat 14 := #v[0, 24, 86, 44, 52, 24, 60, 16, 72, 80, 18, 2, 4, 84]

private theorem bfs1433 : bfsCheck 14 (adjData adj1433) (witnessData witness1433) = true := Eq.refl true

private theorem scores1433 : scoresCheck 14 2 (witnessData witness1433) scaled1433.toList = true := Eq.refl true

private theorem margin1433 : marginCheck 14 (adjData adj1433) scaled1433.toList = true := Eq.refl true

private def vertices1433 : Vector code1433.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1433.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1433.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1433.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1433.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1433.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1433.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1433.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1433.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1433.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1433.extra 0))⟩]

private def edges1433 : List (code1433.Vertex × code1433.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1433.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1433.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1433.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1433.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1433.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1433.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1433.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1433.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1433.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1433.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1433.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1433.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1433.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1433.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1433.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1433.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1433.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1433.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1433.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1433.extra 4))⟩, Sum.inl 3)]

private theorem increasing1433 : MostafaCompact.increasing (vertices1433.toList.map (vertexKey code1433)) = true := Eq.refl true

private theorem verticesChecked1433 : (letI := codeOrder code1433; vertexVector code1433.Vertex) = vertices1433 :=
  vertexVector_of_increasing code1433 vertices1433 increasing1433

private theorem edgesChecked1433 : ((orderedEdges code1433) == edges1433) = true := Eq.refl true

private theorem adjRaw1433 : ((predecessorsFrom code1433 vertices1433 edges1433).toList == adj1433.toList) = true := Eq.refl true

private theorem adjChecked1433 : (letI := codeOrder code1433; indexedPredecessors code1433.graph) = adj1433 := by
  rw [← predecessorsFrom_eq, verticesChecked1433, beq_iff_eq.mp edgesChecked1433]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1433)

private theorem serial1433 : serialCode code1433 = [22, 288, 305, 560, 563] := Eq.refl [22, 288, 305, 560, 563]

private theorem decoded1433 : decodeKey 4 [22, 288, 305, 560, 563] = some code1433 := by
  rw [← serial1433]
  exact decodeKey_serial code1433 (by decide) (by decide +kernel)

private def code1434 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 1, 1, 2].get⟩

private def adj1434 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 13], [1, 6], [2, 9, 11], [7, 9, 12], [3, 8], [2, 5], [6, 10], [4, 5], [8, 13], [4, 12], [5, 11], [2, 10]]

private def witness1434 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 1), (3, 1), (8, 1), (4, 1), (9, 1), (5, 1), (9, 1), (10, 2), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 1), (2, 1), (7, 1), (3, 1), (8, 1), (4, 1), (8, 1), (9, 2), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 1), (1, 1), (6, 1), (2, 1), (7, 1), (3, 1), (7, 1), (8, 2), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (0, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (0, 1), (5, 1), (1, 1), (6, 1), (2, 1), (6, 1), (7, 2), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (1, 1), (4, 1), (0, 1), (5, 1), (1, 1), (5, 1), (6, 2), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (1, 1), (6, 1), (2, 1), (5, 1), (0, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (0, 1), (4, 1), (5, 2), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (3, 2), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 1), (1, 1), (7, 2), (2, 1), (6, 2), (2, 1), (5, 2), (1, 1), (0, 1), (4, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 2), (0, 1)]]

private def scaled1434 : Vector Nat 14 := #v[0, 24, 87, 44, 43, 15, 60, 24, 72, 2, 80, 10, 3, 84]

private theorem bfs1434 : bfsCheck 14 (adjData adj1434) (witnessData witness1434) = true := Eq.refl true

private theorem scores1434 : scoresCheck 14 2 (witnessData witness1434) scaled1434.toList = true := Eq.refl true

private theorem margin1434 : marginCheck 14 (adjData adj1434) scaled1434.toList = true := Eq.refl true

private def vertices1434 : Vector code1434.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1434.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1434.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1434.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1434.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1434.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1434.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1434.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1434.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1434.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1434.extra 0))⟩]

private def edges1434 : List (code1434.Vertex × code1434.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1434.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1434.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1434.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1434.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1434.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1434.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1434.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1434.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1434.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1434.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1434.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1434.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1434.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1434.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1434.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1434.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1434.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1434.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1434.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1434.extra 4))⟩, Sum.inl 3)]

private theorem increasing1434 : MostafaCompact.increasing (vertices1434.toList.map (vertexKey code1434)) = true := Eq.refl true

private theorem verticesChecked1434 : (letI := codeOrder code1434; vertexVector code1434.Vertex) = vertices1434 :=
  vertexVector_of_increasing code1434 vertices1434 increasing1434

private theorem edgesChecked1434 : ((orderedEdges code1434) == edges1434) = true := Eq.refl true

private theorem adjRaw1434 : ((predecessorsFrom code1434 vertices1434 edges1434).toList == adj1434.toList) = true := Eq.refl true

private theorem adjChecked1434 : (letI := codeOrder code1434; indexedPredecessors code1434.graph) = adj1434 := by
  rw [← predecessorsFrom_eq, verticesChecked1434, beq_iff_eq.mp edgesChecked1434]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1434)

private theorem serial1434 : serialCode code1434 = [22, 288, 305, 561, 562] := Eq.refl [22, 288, 305, 561, 562]

private theorem decoded1434 : decodeKey 4 [22, 288, 305, 561, 562] = some code1434 := by
  rw [← serial1434]
  exact decodeKey_serial code1434 (by decide) (by decide +kernel)

private def code1435 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 2, 0, 2].get⟩

private def adj1435 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 13], [1, 6], [2, 5, 11], [4, 8, 12], [3, 9], [2, 8], [5, 7], [6, 10], [9, 13], [4, 12], [5, 11], [2, 10]]

private def witness1435 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 1), (3, 1), (8, 1), (9, 1), (4, 1), (5, 1), (9, 1), (10, 2), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 1), (2, 1), (7, 1), (8, 1), (3, 1), (4, 1), (8, 1), (9, 2), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 1), (1, 1), (6, 1), (7, 1), (2, 1), (3, 1), (7, 1), (8, 2), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (0, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (2, 2), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (0, 1), (5, 1), (6, 1), (1, 1), (2, 1), (6, 1), (7, 2), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 2), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (0, 1), (1, 1), (5, 1), (6, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (4, 1), (5, 2), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 2), (6, 1), (3, 1), (3, 2), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 2), (1, 1), (7, 2), (3, 1), (2, 1), (6, 2), (5, 2), (1, 1), (0, 1), (4, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (0, 1)]]

private def scaled1435 : Vector Nat 14 := #v[0, 24, 88, 44, 52, 17, 60, 16, 4, 72, 80, 9, 2, 84]

private theorem bfs1435 : bfsCheck 14 (adjData adj1435) (witnessData witness1435) = true := Eq.refl true

private theorem scores1435 : scoresCheck 14 2 (witnessData witness1435) scaled1435.toList = true := Eq.refl true

private theorem margin1435 : marginCheck 14 (adjData adj1435) scaled1435.toList = true := Eq.refl true

private def vertices1435 : Vector code1435.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1435.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1435.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1435.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1435.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1435.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1435.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1435.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1435.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1435.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1435.extra 0))⟩]

private def edges1435 : List (code1435.Vertex × code1435.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1435.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1435.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1435.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1435.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1435.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1435.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1435.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1435.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1435.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1435.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1435.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1435.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1435.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1435.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1435.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1435.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1435.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1435.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1435.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1435.extra 4))⟩, Sum.inl 3)]

private theorem increasing1435 : MostafaCompact.increasing (vertices1435.toList.map (vertexKey code1435)) = true := Eq.refl true

private theorem verticesChecked1435 : (letI := codeOrder code1435; vertexVector code1435.Vertex) = vertices1435 :=
  vertexVector_of_increasing code1435 vertices1435 increasing1435

private theorem edgesChecked1435 : ((orderedEdges code1435) == edges1435) = true := Eq.refl true

private theorem adjRaw1435 : ((predecessorsFrom code1435 vertices1435 edges1435).toList == adj1435.toList) = true := Eq.refl true

private theorem adjChecked1435 : (letI := codeOrder code1435; indexedPredecessors code1435.graph) = adj1435 := by
  rw [← predecessorsFrom_eq, verticesChecked1435, beq_iff_eq.mp edgesChecked1435]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1435)

private theorem serial1435 : serialCode code1435 = [22, 288, 306, 560, 562] := Eq.refl [22, 288, 306, 560, 562]

private theorem decoded1435 : decodeKey 4 [22, 288, 306, 560, 562] = some code1435 := by
  rw [← serial1435]
  exact decodeKey_serial code1435 (by decide) (by decide +kernel)

private def code1436 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 2, 1, 1].get⟩

private def adj1436 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 13], [1, 6], [2, 10, 12], [8, 10, 12], [3, 9], [2, 8], [5, 7], [6, 11], [4, 5], [9, 13], [4, 5], [2, 11]]

private def witness1436 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (10, 3), (3, 1), (8, 1), (9, 1), (4, 1), (9, 1), (5, 1), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (9, 3), (2, 1), (7, 1), (8, 1), (3, 1), (8, 1), (4, 1), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (3, 3), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (8, 3), (1, 1), (6, 1), (7, 1), (2, 1), (7, 1), (3, 1), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 2), (5, 1), (2, 1), (3, 3), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(10, 3), (9, 3), (3, 3), (8, 3), (2, 2), (0, 1), (7, 3), (2, 1), (1, 1), (6, 3), (1, 1), (5, 3), (1, 1), (4, 3)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (7, 3), (0, 1), (5, 1), (6, 1), (1, 1), (6, 1), (2, 1), (6, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 2), (3, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (3, 3), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (6, 3), (1, 1), (4, 1), (5, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (1, 1), (6, 1), (3, 2), (2, 1), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 3), (2, 1), (3, 1), (4, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (1, 1), (6, 1), (3, 2), (2, 1), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (4, 3), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1)]]

private def scaled1436 : Vector Nat 14 := #v[0, 72, 266, 132, 137, 25, 180, 66, 28, 216, 21, 240, 21, 252]

private theorem bfs1436 : bfsCheck 14 (adjData adj1436) (witnessData witness1436) = true := Eq.refl true

private theorem scores1436 : scoresCheck 14 6 (witnessData witness1436) scaled1436.toList = true := Eq.refl true

private theorem margin1436 : marginCheck 14 (adjData adj1436) scaled1436.toList = true := Eq.refl true

private def vertices1436 : Vector code1436.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1436.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1436.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1436.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1436.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1436.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1436.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1436.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1436.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1436.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1436.extra 0))⟩]

private def edges1436 : List (code1436.Vertex × code1436.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1436.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1436.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1436.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1436.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1436.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1436.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1436.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1436.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1436.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1436.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1436.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1436.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1436.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1436.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1436.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1436.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1436.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1436.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1436.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1436.extra 4))⟩, Sum.inl 3)]

private theorem increasing1436 : MostafaCompact.increasing (vertices1436.toList.map (vertexKey code1436)) = true := Eq.refl true

private theorem verticesChecked1436 : (letI := codeOrder code1436; vertexVector code1436.Vertex) = vertices1436 :=
  vertexVector_of_increasing code1436 vertices1436 increasing1436

private theorem edgesChecked1436 : ((orderedEdges code1436) == edges1436) = true := Eq.refl true

private theorem adjRaw1436 : ((predecessorsFrom code1436 vertices1436 edges1436).toList == adj1436.toList) = true := Eq.refl true

private theorem adjChecked1436 : (letI := codeOrder code1436; indexedPredecessors code1436.graph) = adj1436 := by
  rw [← predecessorsFrom_eq, verticesChecked1436, beq_iff_eq.mp edgesChecked1436]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1436)

private theorem serial1436 : serialCode code1436 = [22, 288, 306, 561, 561] := Eq.refl [22, 288, 306, 561, 561]

private theorem decoded1436 : decodeKey 4 [22, 288, 306, 561, 561] = some code1436 := by
  rw [← serial1436]
  exact decodeKey_serial code1436 (by decide) (by decide +kernel)

private def code1437 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 1, 1, 0, 2].get⟩

private def adj1437 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 13], [1, 7], [5, 6, 11], [2, 4], [4, 8, 12], [3, 9], [2, 6], [7, 10], [9, 13], [4, 12], [6, 11], [2, 10]]

private def witness1437 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (9, 1), (8, 1), (9, 1), (3, 1), (8, 1), (4, 1), (5, 1), (10, 1), (10, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (8, 1), (7, 1), (8, 1), (2, 1), (7, 1), (3, 1), (4, 1), (9, 1), (9, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (7, 1), (6, 1), (7, 1), (1, 1), (6, 1), (2, 1), (3, 1), (8, 1), (8, 1), (4, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (0, 1), (1, 1), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (1, 1), (2, 2), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (0, 1), (6, 1), (1, 1), (5, 1), (4, 1), (2, 2), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (7, 1), (7, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (6, 1), (6, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (5, 1), (5, 1), (1, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (1, 1), (2, 1), (2, 2), (7, 1), (3, 2), (6, 1), (5, 1), (0, 1), (1, 1), (4, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 2), (3, 2), (1, 1), (7, 1), (2, 1), (6, 1), (5, 1), (1, 1), (0, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (0, 1)]]

private def scaled1437 : Vector Nat 14 := #v[0, 24, 86, 44, 24, 32, 24, 60, 32, 72, 80, 2, 2, 84]

private theorem bfs1437 : bfsCheck 14 (adjData adj1437) (witnessData witness1437) = true := Eq.refl true

private theorem scores1437 : scoresCheck 14 2 (witnessData witness1437) scaled1437.toList = true := Eq.refl true

private theorem margin1437 : marginCheck 14 (adjData adj1437) scaled1437.toList = true := Eq.refl true

private def vertices1437 : Vector code1437.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1437.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1437.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1437.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1437.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1437.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1437.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1437.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1437.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1437.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1437.extra 0))⟩]

private def edges1437 : List (code1437.Vertex × code1437.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1437.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1437.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1437.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1437.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1437.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1437.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1437.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1437.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1437.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1437.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1437.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1437.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1437.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1437.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1437.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1437.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1437.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1437.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1437.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1437.extra 4))⟩, Sum.inl 3)]

private theorem increasing1437 : MostafaCompact.increasing (vertices1437.toList.map (vertexKey code1437)) = true := Eq.refl true

private theorem verticesChecked1437 : (letI := codeOrder code1437; vertexVector code1437.Vertex) = vertices1437 :=
  vertexVector_of_increasing code1437 vertices1437 increasing1437

private theorem edgesChecked1437 : ((orderedEdges code1437) == edges1437) = true := Eq.refl true

private theorem adjRaw1437 : ((predecessorsFrom code1437 vertices1437 edges1437).toList == adj1437.toList) = true := Eq.refl true

private theorem adjChecked1437 : (letI := codeOrder code1437; indexedPredecessors code1437.graph) = adj1437 := by
  rw [← predecessorsFrom_eq, verticesChecked1437, beq_iff_eq.mp edgesChecked1437]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1437)

private theorem serial1437 : serialCode code1437 = [22, 289, 305, 560, 562] := Eq.refl [22, 289, 305, 560, 562]

private theorem decoded1437 : decodeKey 4 [22, 289, 305, 560, 562] = some code1437 := by
  rw [← serial1437]
  exact decodeKey_serial code1437 (by decide) (by decide +kernel)

private def code1438 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 1, 1, 1, 1].get⟩

private def adj1438 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 13], [1, 7], [5, 10, 12], [2, 4], [8, 10, 12], [3, 9], [2, 6], [7, 11], [4, 6], [9, 13], [4, 6], [2, 11]]

private def witness1438 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (9, 1), (8, 1), (9, 1), (3, 1), (8, 1), (4, 1), (10, 2), (5, 1), (10, 2), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (8, 1), (7, 1), (8, 1), (2, 1), (7, 1), (3, 1), (9, 2), (4, 1), (9, 2), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (7, 1), (6, 1), (7, 1), (1, 1), (6, 1), (2, 1), (8, 2), (3, 1), (8, 2), (4, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (0, 1), (1, 1), (2, 2), (6, 1), (3, 3), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (3, 3), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 2), (3, 3), (0, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (0, 1), (5, 1), (1, 1), (7, 2), (2, 1), (7, 2), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (3, 3), (2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (0, 1), (6, 2), (1, 1), (6, 2), (2, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (1, 1), (2, 1), (1, 1), (7, 2), (2, 1), (6, 2), (0, 1), (5, 2), (2, 2), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (0, 1), (5, 2), (1, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (1, 1), (2, 1), (1, 1), (7, 2), (2, 1), (6, 2), (2, 2), (5, 2), (0, 1), (4, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (1, 1), (4, 2), (0, 1)]]

private def scaled1438 : Vector Nat 14 := #v[0, 72, 262, 132, 67, 98, 67, 180, 98, 216, 7, 240, 7, 252]

private theorem bfs1438 : bfsCheck 14 (adjData adj1438) (witnessData witness1438) = true := Eq.refl true

private theorem scores1438 : scoresCheck 14 6 (witnessData witness1438) scaled1438.toList = true := Eq.refl true

private theorem margin1438 : marginCheck 14 (adjData adj1438) scaled1438.toList = true := Eq.refl true

private def vertices1438 : Vector code1438.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1438.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1438.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1438.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1438.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1438.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1438.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1438.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1438.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1438.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1438.extra 0))⟩]

private def edges1438 : List (code1438.Vertex × code1438.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1438.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1438.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1438.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1438.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1438.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1438.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1438.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1438.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1438.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1438.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1438.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1438.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1438.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1438.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1438.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1438.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1438.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1438.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1438.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1438.extra 4))⟩, Sum.inl 3)]

private theorem increasing1438 : MostafaCompact.increasing (vertices1438.toList.map (vertexKey code1438)) = true := Eq.refl true

private theorem verticesChecked1438 : (letI := codeOrder code1438; vertexVector code1438.Vertex) = vertices1438 :=
  vertexVector_of_increasing code1438 vertices1438 increasing1438

private theorem edgesChecked1438 : ((orderedEdges code1438) == edges1438) = true := Eq.refl true

private theorem adjRaw1438 : ((predecessorsFrom code1438 vertices1438 edges1438).toList == adj1438.toList) = true := Eq.refl true

private theorem adjChecked1438 : (letI := codeOrder code1438; indexedPredecessors code1438.graph) = adj1438 := by
  rw [← predecessorsFrom_eq, verticesChecked1438, beq_iff_eq.mp edgesChecked1438]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1438)

private theorem serial1438 : serialCode code1438 = [22, 289, 305, 561, 561] := Eq.refl [22, 289, 305, 561, 561]

private theorem decoded1438 : decodeKey 4 [22, 289, 305, 561, 561] = some code1438 := by
  rw [← serial1438]
  exact decodeKey_serial code1438 (by decide) (by decide +kernel)

private def code1439 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 0, 0, 3].get⟩

private def adj1439 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 13], [1, 6], [2, 5, 9], [2, 4, 11], [3, 7], [6, 8], [7, 12], [4, 10], [9, 11], [5, 10], [8, 13], [2, 12]]

private def witness1439 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (9, 1), (3, 1), (4, 1), (5, 1), (10, 1), (11, 2), (10, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (8, 1), (2, 1), (3, 1), (4, 1), (9, 1), (10, 2), (9, 1), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (7, 1), (1, 1), (2, 1), (3, 1), (8, 1), (9, 2), (8, 1), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (1, 1), (6, 1), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (1, 1), (0, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (6, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (2, 1), (7, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1)], #v[(11, 2), (10, 2), (3, 2), (9, 2), (2, 1), (2, 1), (8, 2), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2), (4, 2)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (2, 1), (1, 1), (7, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1)]]

private def scaled1439 : Vector Nat 14 := #v[0, 24, 80, 44, 29, 29, 60, 72, 80, 11, 2, 11, 84, 84]

private theorem bfs1439 : bfsCheck 14 (adjData adj1439) (witnessData witness1439) = true := Eq.refl true

private theorem scores1439 : scoresCheck 14 2 (witnessData witness1439) scaled1439.toList = true := Eq.refl true

private theorem margin1439 : marginCheck 14 (adjData adj1439) scaled1439.toList = true := Eq.refl true

private def vertices1439 : Vector code1439.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1439.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1439.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1439.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1439.extra 0))⟩]

private def edges1439 : List (code1439.Vertex × code1439.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1439.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1439.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1439.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1439.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1439.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1439.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1439.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1439.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1439.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1439.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1439.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1439.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1439.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1439.extra 4))⟩, Sum.inl 3)]

private theorem increasing1439 : MostafaCompact.increasing (vertices1439.toList.map (vertexKey code1439)) = true := Eq.refl true

private theorem verticesChecked1439 : (letI := codeOrder code1439; vertexVector code1439.Vertex) = vertices1439 :=
  vertexVector_of_increasing code1439 vertices1439 increasing1439

private theorem edgesChecked1439 : ((orderedEdges code1439) == edges1439) = true := Eq.refl true

private theorem adjRaw1439 : ((predecessorsFrom code1439 vertices1439 edges1439).toList == adj1439.toList) = true := Eq.refl true

private theorem adjChecked1439 : (letI := codeOrder code1439; indexedPredecessors code1439.graph) = adj1439 := by
  rw [← predecessorsFrom_eq, verticesChecked1439, beq_iff_eq.mp edgesChecked1439]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1439)

private theorem serial1439 : serialCode code1439 = [23, 288, 304, 560, 563] := Eq.refl [23, 288, 304, 560, 563]

private theorem decoded1439 : decodeKey 4 [23, 288, 304, 560, 563] = some code1439 := by
  rw [← serial1439]
  exact decodeKey_serial code1439 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1428).take 12 = [[21, 289, 306, 560, 562], [21, 289, 306, 561, 561], [22, 288, 304, 560, 564], [22, 288, 304, 561, 563], [22, 288, 304, 562, 562], [22, 288, 305, 560, 563], [22, 288, 305, 561, 562], [22, 288, 306, 560, 562], [22, 288, 306, 561, 561], [22, 289, 305, 560, 562], [22, 289, 305, 561, 561], [23, 288, 304, 560, 563]] :=
  Eq.refl [[21, 289, 306, 560, 562], [21, 289, 306, 561, 561], [22, 288, 304, 560, 564], [22, 288, 304, 561, 563], [22, 288, 304, 562, 562], [22, 288, 305, 560, 563], [22, 288, 305, 561, 562], [22, 288, 306, 560, 562], [22, 288, 306, 561, 561], [22, 289, 305, 560, 562], [22, 289, 305, 561, 561], [23, 288, 304, 560, 563]]

theorem slice1428 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1428 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1428 (MostafaFinal.strict_of_compact code1428 adj1428 witness1428
    scaled1428 6 adjChecked1428.symm bfs1428 scores1428 margin1428)
  (scoresOn_cons decoded1429 (MostafaFinal.strict_of_compact code1429 adj1429 witness1429
    scaled1429 2 adjChecked1429.symm bfs1429 scores1429 margin1429)
  (scoresOn_cons decoded1430 (MostafaFinal.strict_of_compact code1430 adj1430 witness1430
    scaled1430 2 adjChecked1430.symm bfs1430 scores1430 margin1430)
  (scoresOn_cons decoded1431 (MostafaFinal.strict_of_compact code1431 adj1431 witness1431
    scaled1431 6 adjChecked1431.symm bfs1431 scores1431 margin1431)
  (scoresOn_cons decoded1432 (MostafaFinal.strict_of_compact code1432 adj1432 witness1432
    scaled1432 2 adjChecked1432.symm bfs1432 scores1432 margin1432)
  (scoresOn_cons decoded1433 (MostafaFinal.strict_of_compact code1433 adj1433 witness1433
    scaled1433 2 adjChecked1433.symm bfs1433 scores1433 margin1433)
  (scoresOn_cons decoded1434 (MostafaFinal.strict_of_compact code1434 adj1434 witness1434
    scaled1434 2 adjChecked1434.symm bfs1434 scores1434 margin1434)
  (scoresOn_cons decoded1435 (MostafaFinal.strict_of_compact code1435 adj1435 witness1435
    scaled1435 2 adjChecked1435.symm bfs1435 scores1435 margin1435)
  (scoresOn_cons decoded1436 (MostafaFinal.strict_of_compact code1436 adj1436 witness1436
    scaled1436 6 adjChecked1436.symm bfs1436 scores1436 margin1436)
  (scoresOn_cons decoded1437 (MostafaFinal.strict_of_compact code1437 adj1437 witness1437
    scaled1437 2 adjChecked1437.symm bfs1437 scores1437 margin1437)
  (scoresOn_cons decoded1438 (MostafaFinal.strict_of_compact code1438 adj1438 witness1438
    scaled1438 6 adjChecked1438.symm bfs1438 scores1438 margin1438)
  (scoresOn_cons decoded1439 (MostafaFinal.strict_of_compact code1439 adj1439 witness1439
    scaled1439 2 adjChecked1439.symm bfs1439 scores1439 margin1439)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1428N12
