/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1452N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1452 through 1463. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1452N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1452 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 1, 9].get⟩

private def adj1452 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 6], [4, 5, 14], [1, 3], [2, 3], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1452 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (4, 1), (6, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 1), (6, 1), (6, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (6, 2), (4, 1), (5, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (5, 1), (3, 1), (4, 1), (4, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1452 : Vector Nat 15 := #v[0, 36, 57, 53, 20, 25, 47, 41, 35, 29, 25, 27, 33, 39, 45]

private theorem bfs1452 : bfsCheck 15 (adjData adj1452) (witnessData witness1452) = true := Eq.refl true

private theorem scores1452 : scoresCheck 15 2 (witnessData witness1452) scaled1452.toList = true := Eq.refl true

private theorem margin1452 : marginCheck 15 (adjData adj1452) scaled1452.toList = true := Eq.refl true

private def vertices1452 : Vector code1452.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1452.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1452.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1452.extra 4))⟩]

private def edges1452 : List (code1452.Vertex × code1452.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1452.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1452.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1452.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1452.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1452.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1452.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1452.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1452.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1452.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1452.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1452.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1452.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1452.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1452.extra 4))⟩, Sum.inl 3)]

private theorem increasing1452 : MostafaCompact.increasing (vertices1452.toList.map (vertexKey code1452)) = true := Eq.refl true

private theorem verticesChecked1452 : (letI := codeOrder code1452; vertexVector code1452.Vertex) = vertices1452 :=
  vertexVector_of_increasing code1452 vertices1452 increasing1452

private theorem edgesChecked1452 : ((orderedEdges code1452) == edges1452) = true := Eq.refl true

private theorem adjRaw1452 : ((predecessorsFrom code1452 vertices1452 edges1452).toList == adj1452.toList) = true := Eq.refl true

private theorem adjChecked1452 : (letI := codeOrder code1452; indexedPredecessors code1452.graph) = adj1452 := by
  rw [← predecessorsFrom_eq, verticesChecked1452, beq_iff_eq.mp edgesChecked1452]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1452)

private theorem serial1452 : serialCode code1452 = [16, 288, 305, 561, 569] := Eq.refl [16, 288, 305, 561, 569]

private theorem decoded1452 : decodeKey 4 [16, 288, 305, 561, 569] = some code1452 := by
  rw [← serial1452]
  exact decodeKey_serial code1452 (by decide) (by decide +kernel)

private def code1453 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 2, 8].get⟩

private def adj1453 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 6, 14], [1, 3], [2, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1453 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(5, 1), (4, 1), (3, 1), (6, 3), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (6, 3), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1453 : Vector Nat 15 := #v[0, 134, 174, 162, 86, 59, 56, 133, 113, 93, 77, 74, 87, 107, 127]

private theorem bfs1453 : bfsCheck 15 (adjData adj1453) (witnessData witness1453) = true := Eq.refl true

private theorem scores1453 : scoresCheck 15 6 (witnessData witness1453) scaled1453.toList = true := Eq.refl true

private theorem margin1453 : marginCheck 15 (adjData adj1453) scaled1453.toList = true := Eq.refl true

private def vertices1453 : Vector code1453.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1453.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1453.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1453.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1453.extra 4))⟩]

private def edges1453 : List (code1453.Vertex × code1453.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1453.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1453.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1453.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1453.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1453.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1453.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1453.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1453.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1453.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1453.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1453.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1453.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1453.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1453.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1453.extra 4))⟩, Sum.inl 3)]

private theorem increasing1453 : MostafaCompact.increasing (vertices1453.toList.map (vertexKey code1453)) = true := Eq.refl true

private theorem verticesChecked1453 : (letI := codeOrder code1453; vertexVector code1453.Vertex) = vertices1453 :=
  vertexVector_of_increasing code1453 vertices1453 increasing1453

private theorem edgesChecked1453 : ((orderedEdges code1453) == edges1453) = true := Eq.refl true

private theorem adjRaw1453 : ((predecessorsFrom code1453 vertices1453 edges1453).toList == adj1453.toList) = true := Eq.refl true

private theorem adjChecked1453 : (letI := codeOrder code1453; indexedPredecessors code1453.graph) = adj1453 := by
  rw [← predecessorsFrom_eq, verticesChecked1453, beq_iff_eq.mp edgesChecked1453]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1453)

private theorem serial1453 : serialCode code1453 = [16, 288, 305, 562, 568] := Eq.refl [16, 288, 305, 562, 568]

private theorem decoded1453 : decodeKey 4 [16, 288, 305, 562, 568] = some code1453 := by
  rw [← serial1453]
  exact decodeKey_serial code1453 (by decide) (by decide +kernel)

private def code1454 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 3, 7].get⟩

private def adj1454 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 7, 14], [1, 3], [2, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1454 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (5, 1), (3, 1), (4, 1), (6, 2), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1454 : Vector Nat 15 := #v[0, 48, 59, 55, 32, 20, 16, 18, 41, 33, 26, 22, 24, 31, 39]

private theorem bfs1454 : bfsCheck 15 (adjData adj1454) (witnessData witness1454) = true := Eq.refl true

private theorem scores1454 : scoresCheck 15 2 (witnessData witness1454) scaled1454.toList = true := Eq.refl true

private theorem margin1454 : marginCheck 15 (adjData adj1454) scaled1454.toList = true := Eq.refl true

private def vertices1454 : Vector code1454.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1454.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1454.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1454.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1454.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1454.extra 4))⟩]

private def edges1454 : List (code1454.Vertex × code1454.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1454.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1454.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1454.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1454.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1454.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1454.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1454.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1454.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1454.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1454.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1454.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1454.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1454.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1454.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1454.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1454.extra 4))⟩, Sum.inl 3)]

private theorem increasing1454 : MostafaCompact.increasing (vertices1454.toList.map (vertexKey code1454)) = true := Eq.refl true

private theorem verticesChecked1454 : (letI := codeOrder code1454; vertexVector code1454.Vertex) = vertices1454 :=
  vertexVector_of_increasing code1454 vertices1454 increasing1454

private theorem edgesChecked1454 : ((orderedEdges code1454) == edges1454) = true := Eq.refl true

private theorem adjRaw1454 : ((predecessorsFrom code1454 vertices1454 edges1454).toList == adj1454.toList) = true := Eq.refl true

private theorem adjChecked1454 : (letI := codeOrder code1454; indexedPredecessors code1454.graph) = adj1454 := by
  rw [← predecessorsFrom_eq, verticesChecked1454, beq_iff_eq.mp edgesChecked1454]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1454)

private theorem serial1454 : serialCode code1454 = [16, 288, 305, 563, 567] := Eq.refl [16, 288, 305, 563, 567]

private theorem decoded1454 : decodeKey 4 [16, 288, 305, 563, 567] = some code1454 := by
  rw [← serial1454]
  exact decodeKey_serial code1454 (by decide) (by decide +kernel)

private def code1455 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 4, 6].get⟩

private def adj1455 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 9], [4, 8, 14], [1, 3], [2, 6], [5, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1455 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 3), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 2), (2, 1), (3, 1), (6, 3), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1455 : Vector Nat 15 := #v[0, 151, 188, 176, 103, 77, 55, 52, 71, 111, 83, 64, 61, 77, 105]

private theorem bfs1455 : bfsCheck 15 (adjData adj1455) (witnessData witness1455) = true := Eq.refl true

private theorem scores1455 : scoresCheck 15 6 (witnessData witness1455) scaled1455.toList = true := Eq.refl true

private theorem margin1455 : marginCheck 15 (adjData adj1455) scaled1455.toList = true := Eq.refl true

private def vertices1455 : Vector code1455.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1455.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1455.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1455.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1455.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1455.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1455.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1455.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1455.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1455.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1455.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1455.extra 4))⟩]

private def edges1455 : List (code1455.Vertex × code1455.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1455.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1455.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1455.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1455.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1455.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1455.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1455.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1455.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1455.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1455.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1455.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1455.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1455.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1455.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1455.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1455.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1455.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1455.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1455.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1455.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1455.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1455.extra 4))⟩, Sum.inl 3)]

private theorem increasing1455 : MostafaCompact.increasing (vertices1455.toList.map (vertexKey code1455)) = true := Eq.refl true

private theorem verticesChecked1455 : (letI := codeOrder code1455; vertexVector code1455.Vertex) = vertices1455 :=
  vertexVector_of_increasing code1455 vertices1455 increasing1455

private theorem edgesChecked1455 : ((orderedEdges code1455) == edges1455) = true := Eq.refl true

private theorem adjRaw1455 : ((predecessorsFrom code1455 vertices1455 edges1455).toList == adj1455.toList) = true := Eq.refl true

private theorem adjChecked1455 : (letI := codeOrder code1455; indexedPredecessors code1455.graph) = adj1455 := by
  rw [← predecessorsFrom_eq, verticesChecked1455, beq_iff_eq.mp edgesChecked1455]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1455)

private theorem serial1455 : serialCode code1455 = [16, 288, 305, 564, 566] := Eq.refl [16, 288, 305, 564, 566]

private theorem decoded1455 : decodeKey 4 [16, 288, 305, 564, 566] = some code1455 := by
  rw [← serial1455]
  exact decodeKey_serial code1455 (by decide) (by decide +kernel)

private def code1456 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 5, 5].get⟩

private def adj1456 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 10], [4, 9, 14], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8], [2, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1456 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1456 : Vector Nat 15 := #v[0, 50, 63, 59, 34, 31, 22, 18, 20, 29, 31, 22, 18, 20, 29]

private theorem bfs1456 : bfsCheck 15 (adjData adj1456) (witnessData witness1456) = true := Eq.refl true

private theorem scores1456 : scoresCheck 15 2 (witnessData witness1456) scaled1456.toList = true := Eq.refl true

private theorem margin1456 : marginCheck 15 (adjData adj1456) scaled1456.toList = true := Eq.refl true

private def vertices1456 : Vector code1456.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1456.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1456.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1456.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1456.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1456.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1456.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1456.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1456.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1456.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1456.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1456.extra 4))⟩]

private def edges1456 : List (code1456.Vertex × code1456.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1456.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1456.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1456.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1456.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1456.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1456.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1456.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1456.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1456.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1456.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1456.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1456.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1456.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1456.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1456.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1456.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1456.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1456.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1456.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1456.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1456.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1456.extra 4))⟩, Sum.inl 3)]

private theorem increasing1456 : MostafaCompact.increasing (vertices1456.toList.map (vertexKey code1456)) = true := Eq.refl true

private theorem verticesChecked1456 : (letI := codeOrder code1456; vertexVector code1456.Vertex) = vertices1456 :=
  vertexVector_of_increasing code1456 vertices1456 increasing1456

private theorem edgesChecked1456 : ((orderedEdges code1456) == edges1456) = true := Eq.refl true

private theorem adjRaw1456 : ((predecessorsFrom code1456 vertices1456 edges1456).toList == adj1456.toList) = true := Eq.refl true

private theorem adjChecked1456 : (letI := codeOrder code1456; indexedPredecessors code1456.graph) = adj1456 := by
  rw [← predecessorsFrom_eq, verticesChecked1456, beq_iff_eq.mp edgesChecked1456]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1456)

private theorem serial1456 : serialCode code1456 = [16, 288, 305, 565, 565] := Eq.refl [16, 288, 305, 565, 565]

private theorem decoded1456 : decodeKey 4 [16, 288, 305, 565, 565] = some code1456 := by
  rw [← serial1456]
  exact decodeKey_serial code1456 (by decide) (by decide +kernel)

private def code1457 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 0, 9].get⟩

private def adj1457 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 5, 14], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1457 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1457 : Vector Nat 15 := #v[0, 37, 77, 65, 4, 11, 49, 41, 33, 25, 20, 23, 31, 39, 47]

private theorem bfs1457 : bfsCheck 15 (adjData adj1457) (witnessData witness1457) = true := Eq.refl true

private theorem scores1457 : scoresCheck 15 2 (witnessData witness1457) scaled1457.toList = true := Eq.refl true

private theorem margin1457 : marginCheck 15 (adjData adj1457) scaled1457.toList = true := Eq.refl true

private def vertices1457 : Vector code1457.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1457.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1457.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1457.extra 4))⟩]

private def edges1457 : List (code1457.Vertex × code1457.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1457.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1457.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1457.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1457.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1457.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1457.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1457.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1457.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1457.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1457.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1457.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1457.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1457.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1457.extra 4))⟩, Sum.inl 3)]

private theorem increasing1457 : MostafaCompact.increasing (vertices1457.toList.map (vertexKey code1457)) = true := Eq.refl true

private theorem verticesChecked1457 : (letI := codeOrder code1457; vertexVector code1457.Vertex) = vertices1457 :=
  vertexVector_of_increasing code1457 vertices1457 increasing1457

private theorem edgesChecked1457 : ((orderedEdges code1457) == edges1457) = true := Eq.refl true

private theorem adjRaw1457 : ((predecessorsFrom code1457 vertices1457 edges1457).toList == adj1457.toList) = true := Eq.refl true

private theorem adjChecked1457 : (letI := codeOrder code1457; indexedPredecessors code1457.graph) = adj1457 := by
  rw [← predecessorsFrom_eq, verticesChecked1457, beq_iff_eq.mp edgesChecked1457]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1457)

private theorem serial1457 : serialCode code1457 = [16, 288, 306, 560, 569] := Eq.refl [16, 288, 306, 560, 569]

private theorem decoded1457 : decodeKey 4 [16, 288, 306, 560, 569] = some code1457 := by
  rw [← serial1457]
  exact decodeKey_serial code1457 (by decide) (by decide +kernel)

private def code1458 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 1, 8].get⟩

private def adj1458 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 7], [5, 6, 14], [1, 5], [3, 4], [2, 3], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1458 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (6, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 1), (3, 1), (5, 1), (4, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1458 : Vector Nat 15 := #v[0, 41, 67, 57, 16, 19, 32, 46, 38, 30, 24, 22, 26, 34, 42]

private theorem bfs1458 : bfsCheck 15 (adjData adj1458) (witnessData witness1458) = true := Eq.refl true

private theorem scores1458 : scoresCheck 15 2 (witnessData witness1458) scaled1458.toList = true := Eq.refl true

private theorem margin1458 : marginCheck 15 (adjData adj1458) scaled1458.toList = true := Eq.refl true

private def vertices1458 : Vector code1458.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1458.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1458.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1458.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1458.extra 4))⟩]

private def edges1458 : List (code1458.Vertex × code1458.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1458.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1458.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1458.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1458.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1458.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1458.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1458.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1458.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1458.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1458.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1458.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1458.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1458.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1458.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1458.extra 4))⟩, Sum.inl 3)]

private theorem increasing1458 : MostafaCompact.increasing (vertices1458.toList.map (vertexKey code1458)) = true := Eq.refl true

private theorem verticesChecked1458 : (letI := codeOrder code1458; vertexVector code1458.Vertex) = vertices1458 :=
  vertexVector_of_increasing code1458 vertices1458 increasing1458

private theorem edgesChecked1458 : ((orderedEdges code1458) == edges1458) = true := Eq.refl true

private theorem adjRaw1458 : ((predecessorsFrom code1458 vertices1458 edges1458).toList == adj1458.toList) = true := Eq.refl true

private theorem adjChecked1458 : (letI := codeOrder code1458; indexedPredecessors code1458.graph) = adj1458 := by
  rw [← predecessorsFrom_eq, verticesChecked1458, beq_iff_eq.mp edgesChecked1458]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1458)

private theorem serial1458 : serialCode code1458 = [16, 288, 306, 561, 568] := Eq.refl [16, 288, 306, 561, 568]

private theorem decoded1458 : decodeKey 4 [16, 288, 306, 561, 568] = some code1458 := by
  rw [← serial1458]
  exact decodeKey_serial code1458 (by decide) (by decide +kernel)

private def code1459 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 2, 7].get⟩

private def adj1459 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 7, 14], [1, 5], [3, 4], [2, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1459 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (6, 2), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (6, 2), (5, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 1), (3, 1), (5, 1), (4, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1459 : Vector Nat 15 := #v[0, 44, 60, 52, 25, 25, 24, 22, 42, 34, 27, 23, 24, 30, 38]

private theorem bfs1459 : bfsCheck 15 (adjData adj1459) (witnessData witness1459) = true := Eq.refl true

private theorem scores1459 : scoresCheck 15 2 (witnessData witness1459) scaled1459.toList = true := Eq.refl true

private theorem margin1459 : marginCheck 15 (adjData adj1459) scaled1459.toList = true := Eq.refl true

private def vertices1459 : Vector code1459.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1459.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1459.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1459.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1459.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1459.extra 4))⟩]

private def edges1459 : List (code1459.Vertex × code1459.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1459.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1459.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1459.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1459.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1459.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1459.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1459.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1459.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1459.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1459.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1459.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1459.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1459.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1459.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1459.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1459.extra 4))⟩, Sum.inl 3)]

private theorem increasing1459 : MostafaCompact.increasing (vertices1459.toList.map (vertexKey code1459)) = true := Eq.refl true

private theorem verticesChecked1459 : (letI := codeOrder code1459; vertexVector code1459.Vertex) = vertices1459 :=
  vertexVector_of_increasing code1459 vertices1459 increasing1459

private theorem edgesChecked1459 : ((orderedEdges code1459) == edges1459) = true := Eq.refl true

private theorem adjRaw1459 : ((predecessorsFrom code1459 vertices1459 edges1459).toList == adj1459.toList) = true := Eq.refl true

private theorem adjChecked1459 : (letI := codeOrder code1459; indexedPredecessors code1459.graph) = adj1459 := by
  rw [← predecessorsFrom_eq, verticesChecked1459, beq_iff_eq.mp edgesChecked1459]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1459)

private theorem serial1459 : serialCode code1459 = [16, 288, 306, 562, 567] := Eq.refl [16, 288, 306, 562, 567]

private theorem decoded1459 : decodeKey 4 [16, 288, 306, 562, 567] = some code1459 := by
  rw [← serial1459]
  exact decodeKey_serial code1459 (by decide) (by decide +kernel)

private def code1460 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 3, 6].get⟩

private def adj1460 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 9], [5, 8, 14], [1, 5], [3, 4], [2, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1460 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1460 : Vector Nat 15 := #v[0, 47, 60, 52, 28, 28, 24, 20, 21, 38, 30, 24, 22, 26, 34]

private theorem bfs1460 : bfsCheck 15 (adjData adj1460) (witnessData witness1460) = true := Eq.refl true

private theorem scores1460 : scoresCheck 15 2 (witnessData witness1460) scaled1460.toList = true := Eq.refl true

private theorem margin1460 : marginCheck 15 (adjData adj1460) scaled1460.toList = true := Eq.refl true

private def vertices1460 : Vector code1460.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1460.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1460.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1460.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1460.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1460.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1460.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1460.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1460.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1460.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1460.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1460.extra 4))⟩]

private def edges1460 : List (code1460.Vertex × code1460.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1460.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1460.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1460.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1460.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1460.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1460.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1460.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1460.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1460.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1460.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1460.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1460.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1460.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1460.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1460.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1460.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1460.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1460.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1460.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1460.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1460.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1460.extra 4))⟩, Sum.inl 3)]

private theorem increasing1460 : MostafaCompact.increasing (vertices1460.toList.map (vertexKey code1460)) = true := Eq.refl true

private theorem verticesChecked1460 : (letI := codeOrder code1460; vertexVector code1460.Vertex) = vertices1460 :=
  vertexVector_of_increasing code1460 vertices1460 increasing1460

private theorem edgesChecked1460 : ((orderedEdges code1460) == edges1460) = true := Eq.refl true

private theorem adjRaw1460 : ((predecessorsFrom code1460 vertices1460 edges1460).toList == adj1460.toList) = true := Eq.refl true

private theorem adjChecked1460 : (letI := codeOrder code1460; indexedPredecessors code1460.graph) = adj1460 := by
  rw [← predecessorsFrom_eq, verticesChecked1460, beq_iff_eq.mp edgesChecked1460]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1460)

private theorem serial1460 : serialCode code1460 = [16, 288, 306, 563, 566] := Eq.refl [16, 288, 306, 563, 566]

private theorem decoded1460 : decodeKey 4 [16, 288, 306, 563, 566] = some code1460 := by
  rw [← serial1460]
  exact decodeKey_serial code1460 (by decide) (by decide +kernel)

private def code1461 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 4, 5].get⟩

private def adj1461 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 10], [5, 9, 14], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [3, 8], [2, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1461 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1461 : Vector Nat 15 := #v[0, 48, 61, 53, 29, 29, 28, 22, 20, 24, 33, 25, 21, 22, 29]

private theorem bfs1461 : bfsCheck 15 (adjData adj1461) (witnessData witness1461) = true := Eq.refl true

private theorem scores1461 : scoresCheck 15 2 (witnessData witness1461) scaled1461.toList = true := Eq.refl true

private theorem margin1461 : marginCheck 15 (adjData adj1461) scaled1461.toList = true := Eq.refl true

private def vertices1461 : Vector code1461.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1461.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1461.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1461.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1461.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1461.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1461.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1461.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1461.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1461.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1461.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1461.extra 4))⟩]

private def edges1461 : List (code1461.Vertex × code1461.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1461.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1461.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1461.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1461.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1461.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1461.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1461.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1461.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1461.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1461.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1461.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1461.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1461.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1461.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1461.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1461.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1461.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1461.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1461.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1461.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1461.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1461.extra 4))⟩, Sum.inl 3)]

private theorem increasing1461 : MostafaCompact.increasing (vertices1461.toList.map (vertexKey code1461)) = true := Eq.refl true

private theorem verticesChecked1461 : (letI := codeOrder code1461; vertexVector code1461.Vertex) = vertices1461 :=
  vertexVector_of_increasing code1461 vertices1461 increasing1461

private theorem edgesChecked1461 : ((orderedEdges code1461) == edges1461) = true := Eq.refl true

private theorem adjRaw1461 : ((predecessorsFrom code1461 vertices1461 edges1461).toList == adj1461.toList) = true := Eq.refl true

private theorem adjChecked1461 : (letI := codeOrder code1461; indexedPredecessors code1461.graph) = adj1461 := by
  rw [← predecessorsFrom_eq, verticesChecked1461, beq_iff_eq.mp edgesChecked1461]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1461)

private theorem serial1461 : serialCode code1461 = [16, 288, 306, 564, 565] := Eq.refl [16, 288, 306, 564, 565]

private theorem decoded1461 : decodeKey 4 [16, 288, 306, 564, 565] = some code1461 := by
  rw [← serial1461]
  exact decodeKey_serial code1461 (by decide) (by decide +kernel)

private def code1462 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 0, 8].get⟩

private def adj1462 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 6, 14], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1462 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (7, 3), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (6, 1), (7, 3), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (7, 3), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1462 : Vector Nat 15 := #v[0, 138, 245, 212, 32, 26, 60, 141, 111, 81, 56, 53, 75, 105, 135]

private theorem bfs1462 : bfsCheck 15 (adjData adj1462) (witnessData witness1462) = true := Eq.refl true

private theorem scores1462 : scoresCheck 15 6 (witnessData witness1462) scaled1462.toList = true := Eq.refl true

private theorem margin1462 : marginCheck 15 (adjData adj1462) scaled1462.toList = true := Eq.refl true

private def vertices1462 : Vector code1462.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1462.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1462.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1462.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1462.extra 4))⟩]

private def edges1462 : List (code1462.Vertex × code1462.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1462.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1462.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1462.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1462.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1462.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1462.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1462.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1462.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1462.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1462.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1462.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1462.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1462.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1462.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1462.extra 4))⟩, Sum.inl 3)]

private theorem increasing1462 : MostafaCompact.increasing (vertices1462.toList.map (vertexKey code1462)) = true := Eq.refl true

private theorem verticesChecked1462 : (letI := codeOrder code1462; vertexVector code1462.Vertex) = vertices1462 :=
  vertexVector_of_increasing code1462 vertices1462 increasing1462

private theorem edgesChecked1462 : ((orderedEdges code1462) == edges1462) = true := Eq.refl true

private theorem adjRaw1462 : ((predecessorsFrom code1462 vertices1462 edges1462).toList == adj1462.toList) = true := Eq.refl true

private theorem adjChecked1462 : (letI := codeOrder code1462; indexedPredecessors code1462.graph) = adj1462 := by
  rw [← predecessorsFrom_eq, verticesChecked1462, beq_iff_eq.mp edgesChecked1462]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1462)

private theorem serial1462 : serialCode code1462 = [16, 288, 307, 560, 568] := Eq.refl [16, 288, 307, 560, 568]

private theorem decoded1462 : decodeKey 4 [16, 288, 307, 560, 568] = some code1462 := by
  rw [← serial1462]
  exact decodeKey_serial code1462 (by decide) (by decide +kernel)

private def code1463 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 1, 7].get⟩

private def adj1463 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 7, 8], [6, 7, 14], [1, 5], [4, 6], [3, 5], [2, 3], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1463 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 1), (6, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (6, 1), (6, 1), (5, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (6, 1), (5, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1463 : Vector Nat 15 := #v[0, 46, 73, 60, 16, 14, 20, 37, 43, 33, 24, 19, 21, 29, 39]

private theorem bfs1463 : bfsCheck 15 (adjData adj1463) (witnessData witness1463) = true := Eq.refl true

private theorem scores1463 : scoresCheck 15 2 (witnessData witness1463) scaled1463.toList = true := Eq.refl true

private theorem margin1463 : marginCheck 15 (adjData adj1463) scaled1463.toList = true := Eq.refl true

private def vertices1463 : Vector code1463.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1463.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1463.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1463.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1463.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1463.extra 4))⟩]

private def edges1463 : List (code1463.Vertex × code1463.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1463.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1463.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1463.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1463.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1463.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1463.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1463.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1463.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1463.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1463.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1463.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1463.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1463.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1463.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1463.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1463.extra 4))⟩, Sum.inl 3)]

private theorem increasing1463 : MostafaCompact.increasing (vertices1463.toList.map (vertexKey code1463)) = true := Eq.refl true

private theorem verticesChecked1463 : (letI := codeOrder code1463; vertexVector code1463.Vertex) = vertices1463 :=
  vertexVector_of_increasing code1463 vertices1463 increasing1463

private theorem edgesChecked1463 : ((orderedEdges code1463) == edges1463) = true := Eq.refl true

private theorem adjRaw1463 : ((predecessorsFrom code1463 vertices1463 edges1463).toList == adj1463.toList) = true := Eq.refl true

private theorem adjChecked1463 : (letI := codeOrder code1463; indexedPredecessors code1463.graph) = adj1463 := by
  rw [← predecessorsFrom_eq, verticesChecked1463, beq_iff_eq.mp edgesChecked1463]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1463)

private theorem serial1463 : serialCode code1463 = [16, 288, 307, 561, 567] := Eq.refl [16, 288, 307, 561, 567]

private theorem decoded1463 : decodeKey 4 [16, 288, 307, 561, 567] = some code1463 := by
  rw [← serial1463]
  exact decodeKey_serial code1463 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1452).take 12 = [[16, 288, 305, 561, 569], [16, 288, 305, 562, 568], [16, 288, 305, 563, 567], [16, 288, 305, 564, 566], [16, 288, 305, 565, 565], [16, 288, 306, 560, 569], [16, 288, 306, 561, 568], [16, 288, 306, 562, 567], [16, 288, 306, 563, 566], [16, 288, 306, 564, 565], [16, 288, 307, 560, 568], [16, 288, 307, 561, 567]] :=
  Eq.refl [[16, 288, 305, 561, 569], [16, 288, 305, 562, 568], [16, 288, 305, 563, 567], [16, 288, 305, 564, 566], [16, 288, 305, 565, 565], [16, 288, 306, 560, 569], [16, 288, 306, 561, 568], [16, 288, 306, 562, 567], [16, 288, 306, 563, 566], [16, 288, 306, 564, 565], [16, 288, 307, 560, 568], [16, 288, 307, 561, 567]]

theorem slice1452 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1452 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1452 (MostafaFinal.strict_of_compact code1452 adj1452 witness1452
    scaled1452 2 adjChecked1452.symm bfs1452 scores1452 margin1452)
  (scoresOn_cons decoded1453 (MostafaFinal.strict_of_compact code1453 adj1453 witness1453
    scaled1453 6 adjChecked1453.symm bfs1453 scores1453 margin1453)
  (scoresOn_cons decoded1454 (MostafaFinal.strict_of_compact code1454 adj1454 witness1454
    scaled1454 2 adjChecked1454.symm bfs1454 scores1454 margin1454)
  (scoresOn_cons decoded1455 (MostafaFinal.strict_of_compact code1455 adj1455 witness1455
    scaled1455 6 adjChecked1455.symm bfs1455 scores1455 margin1455)
  (scoresOn_cons decoded1456 (MostafaFinal.strict_of_compact code1456 adj1456 witness1456
    scaled1456 2 adjChecked1456.symm bfs1456 scores1456 margin1456)
  (scoresOn_cons decoded1457 (MostafaFinal.strict_of_compact code1457 adj1457 witness1457
    scaled1457 2 adjChecked1457.symm bfs1457 scores1457 margin1457)
  (scoresOn_cons decoded1458 (MostafaFinal.strict_of_compact code1458 adj1458 witness1458
    scaled1458 2 adjChecked1458.symm bfs1458 scores1458 margin1458)
  (scoresOn_cons decoded1459 (MostafaFinal.strict_of_compact code1459 adj1459 witness1459
    scaled1459 2 adjChecked1459.symm bfs1459 scores1459 margin1459)
  (scoresOn_cons decoded1460 (MostafaFinal.strict_of_compact code1460 adj1460 witness1460
    scaled1460 2 adjChecked1460.symm bfs1460 scores1460 margin1460)
  (scoresOn_cons decoded1461 (MostafaFinal.strict_of_compact code1461 adj1461 witness1461
    scaled1461 2 adjChecked1461.symm bfs1461 scores1461 margin1461)
  (scoresOn_cons decoded1462 (MostafaFinal.strict_of_compact code1462 adj1462 witness1462
    scaled1462 6 adjChecked1462.symm bfs1462 scores1462 margin1462)
  (scoresOn_cons decoded1463 (MostafaFinal.strict_of_compact code1463 adj1463 witness1463
    scaled1463 2 adjChecked1463.symm bfs1463 scores1463 margin1463)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1452N12
