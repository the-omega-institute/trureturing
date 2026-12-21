/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1392N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1392 through 1403. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1392N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1392 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 3, 1, 1].get⟩

private def adj1392 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [7, 12, 13], [2, 7], [11, 12, 13], [4, 5], [2, 3], [2, 10], [9, 11], [6, 10], [4, 6], [4, 6]]

private def witness1392 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (8, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (7, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (6, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (4, 1), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 2), (4, 2), (0, 1), (3, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (4, 1), (1, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1392 : Vector Nat 14 := #v[0, 24, 84, 44, 35, 46, 19, 40, 60, 36, 30, 24, 6, 6]

private theorem bfs1392 : bfsCheck 14 (adjData adj1392) (witnessData witness1392) = true := Eq.refl true

private theorem scores1392 : scoresCheck 14 2 (witnessData witness1392) scaled1392.toList = true := Eq.refl true

private theorem margin1392 : marginCheck 14 (adjData adj1392) scaled1392.toList = true := Eq.refl true

private def vertices1392 : Vector code1392.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1392.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1392.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1392.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1392.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1392.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1392.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1392.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1392.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1392.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1392.extra 4))⟩]

private def edges1392 : List (code1392.Vertex × code1392.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1392.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1392.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1392.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1392.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1392.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1392.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1392.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1392.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1392.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1392.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1392.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1392.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1392.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1392.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1392.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1392.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1392.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1392.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1392.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1392.extra 4))⟩, Sum.inl 3)]

private theorem increasing1392 : MostafaCompact.increasing (vertices1392.toList.map (vertexKey code1392)) = true := Eq.refl true

private theorem verticesChecked1392 : (letI := codeOrder code1392; vertexVector code1392.Vertex) = vertices1392 :=
  vertexVector_of_increasing code1392 vertices1392 increasing1392

private theorem edgesChecked1392 : ((orderedEdges code1392) == edges1392) = true := Eq.refl true

private theorem adjRaw1392 : ((predecessorsFrom code1392 vertices1392 edges1392).toList == adj1392.toList) = true := Eq.refl true

private theorem adjChecked1392 : (letI := codeOrder code1392; indexedPredecessors code1392.graph) = adj1392 := by
  rw [← predecessorsFrom_eq, verticesChecked1392, beq_iff_eq.mp edgesChecked1392]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1392)

private theorem serial1392 : serialCode code1392 = [19, 290, 307, 561, 561] := Eq.refl [19, 290, 307, 561, 561]

private theorem decoded1392 : decodeKey 4 [19, 290, 307, 561, 561] = some code1392 := by
  rw [← serial1392]
  exact decodeKey_serial code1392 (by decide) (by decide +kernel)

private def code1393 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 0, 6].get⟩

private def adj1393 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 5, 8], [2, 4, 13], [3, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1393 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (4, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (4, 2), (3, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1393 : Vector Nat 14 := #v[0, 24, 80, 44, 45, 45, 60, 72, 33, 21, 9, 9, 21, 33]

private theorem bfs1393 : bfsCheck 14 (adjData adj1393) (witnessData witness1393) = true := Eq.refl true

private theorem scores1393 : scoresCheck 14 2 (witnessData witness1393) scaled1393.toList = true := Eq.refl true

private theorem margin1393 : marginCheck 14 (adjData adj1393) scaled1393.toList = true := Eq.refl true

private def vertices1393 : Vector code1393.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1393.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1393.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1393.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1393.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1393.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1393.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1393.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1393.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1393.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1393.extra 4))⟩]

private def edges1393 : List (code1393.Vertex × code1393.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1393.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1393.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1393.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1393.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1393.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1393.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1393.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1393.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1393.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1393.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1393.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1393.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1393.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1393.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1393.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1393.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1393.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1393.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1393.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1393.extra 4))⟩, Sum.inl 3)]

private theorem increasing1393 : MostafaCompact.increasing (vertices1393.toList.map (vertexKey code1393)) = true := Eq.refl true

private theorem verticesChecked1393 : (letI := codeOrder code1393; vertexVector code1393.Vertex) = vertices1393 :=
  vertexVector_of_increasing code1393 vertices1393 increasing1393

private theorem edgesChecked1393 : ((orderedEdges code1393) == edges1393) = true := Eq.refl true

private theorem adjRaw1393 : ((predecessorsFrom code1393 vertices1393 edges1393).toList == adj1393.toList) = true := Eq.refl true

private theorem adjChecked1393 : (letI := codeOrder code1393; indexedPredecessors code1393.graph) = adj1393 := by
  rw [← predecessorsFrom_eq, verticesChecked1393, beq_iff_eq.mp edgesChecked1393]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1393)

private theorem serial1393 : serialCode code1393 = [20, 288, 304, 560, 566] := Eq.refl [20, 288, 304, 560, 566]

private theorem decoded1393 : decodeKey 4 [20, 288, 304, 560, 566] = some code1393 := by
  rw [← serial1393]
  exact decodeKey_serial code1393 (by decide) (by decide +kernel)

private def code1394 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 1, 5].get⟩

private def adj1394 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 9], [2, 8, 13], [3, 7], [2, 6], [4, 5], [4, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1394 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 2), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (1, 1), (4, 2), (3, 2), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (4, 3), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 1), (3, 1), (6, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 3), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1394 : Vector Nat 14 := #v[0, 72, 255, 132, 137, 137, 180, 216, 15, 81, 43, 24, 43, 81]

private theorem bfs1394 : bfsCheck 14 (adjData adj1394) (witnessData witness1394) = true := Eq.refl true

private theorem scores1394 : scoresCheck 14 6 (witnessData witness1394) scaled1394.toList = true := Eq.refl true

private theorem margin1394 : marginCheck 14 (adjData adj1394) scaled1394.toList = true := Eq.refl true

private def vertices1394 : Vector code1394.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1394.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1394.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1394.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1394.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1394.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1394.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1394.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1394.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1394.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1394.extra 4))⟩]

private def edges1394 : List (code1394.Vertex × code1394.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1394.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1394.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1394.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1394.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1394.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1394.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1394.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1394.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1394.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1394.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1394.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1394.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1394.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1394.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1394.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1394.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1394.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1394.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1394.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1394.extra 4))⟩, Sum.inl 3)]

private theorem increasing1394 : MostafaCompact.increasing (vertices1394.toList.map (vertexKey code1394)) = true := Eq.refl true

private theorem verticesChecked1394 : (letI := codeOrder code1394; vertexVector code1394.Vertex) = vertices1394 :=
  vertexVector_of_increasing code1394 vertices1394 increasing1394

private theorem edgesChecked1394 : ((orderedEdges code1394) == edges1394) = true := Eq.refl true

private theorem adjRaw1394 : ((predecessorsFrom code1394 vertices1394 edges1394).toList == adj1394.toList) = true := Eq.refl true

private theorem adjChecked1394 : (letI := codeOrder code1394; indexedPredecessors code1394.graph) = adj1394 := by
  rw [← predecessorsFrom_eq, verticesChecked1394, beq_iff_eq.mp edgesChecked1394]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1394)

private theorem serial1394 : serialCode code1394 = [20, 288, 304, 561, 565] := Eq.refl [20, 288, 304, 561, 565]

private theorem decoded1394 : decodeKey 4 [20, 288, 304, 561, 565] = some code1394 := by
  rw [← serial1394]
  exact decodeKey_serial code1394 (by decide) (by decide +kernel)

private def code1395 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 2, 4].get⟩

private def adj1395 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 10], [2, 9, 13], [3, 7], [2, 6], [4, 9], [5, 8], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1395 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (7, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1395 : Vector Nat 14 := #v[0, 24, 86, 44, 46, 46, 60, 72, 5, 5, 20, 7, 7, 20]

private theorem bfs1395 : bfsCheck 14 (adjData adj1395) (witnessData witness1395) = true := Eq.refl true

private theorem scores1395 : scoresCheck 14 2 (witnessData witness1395) scaled1395.toList = true := Eq.refl true

private theorem margin1395 : marginCheck 14 (adjData adj1395) scaled1395.toList = true := Eq.refl true

private def vertices1395 : Vector code1395.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1395.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1395.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1395.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1395.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1395.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1395.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1395.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1395.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1395.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1395.extra 4))⟩]

private def edges1395 : List (code1395.Vertex × code1395.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1395.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1395.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1395.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1395.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1395.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1395.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1395.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1395.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1395.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1395.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1395.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1395.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1395.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1395.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1395.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1395.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1395.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1395.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1395.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1395.extra 4))⟩, Sum.inl 3)]

private theorem increasing1395 : MostafaCompact.increasing (vertices1395.toList.map (vertexKey code1395)) = true := Eq.refl true

private theorem verticesChecked1395 : (letI := codeOrder code1395; vertexVector code1395.Vertex) = vertices1395 :=
  vertexVector_of_increasing code1395 vertices1395 increasing1395

private theorem edgesChecked1395 : ((orderedEdges code1395) == edges1395) = true := Eq.refl true

private theorem adjRaw1395 : ((predecessorsFrom code1395 vertices1395 edges1395).toList == adj1395.toList) = true := Eq.refl true

private theorem adjChecked1395 : (letI := codeOrder code1395; indexedPredecessors code1395.graph) = adj1395 := by
  rw [← predecessorsFrom_eq, verticesChecked1395, beq_iff_eq.mp edgesChecked1395]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1395)

private theorem serial1395 : serialCode code1395 = [20, 288, 304, 562, 564] := Eq.refl [20, 288, 304, 562, 564]

private theorem decoded1395 : decodeKey 4 [20, 288, 304, 562, 564] = some code1395 := by
  rw [← serial1395]
  exact decodeKey_serial code1395 (by decide) (by decide +kernel)

private def code1396 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 3, 3].get⟩

private def adj1396 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 11], [2, 10, 13], [3, 7], [2, 6], [4, 9], [8, 10], [5, 9], [4, 12], [11, 13], [5, 12]]

private def witness1396 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (2, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 2), (4, 1), (3, 1), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (2, 1), (5, 2), (4, 2), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (1, 1), (4, 1), (3, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1396 : Vector Nat 14 := #v[0, 72, 262, 132, 143, 143, 180, 216, 38, 16, 38, 38, 16, 38]

private theorem bfs1396 : bfsCheck 14 (adjData adj1396) (witnessData witness1396) = true := Eq.refl true

private theorem scores1396 : scoresCheck 14 6 (witnessData witness1396) scaled1396.toList = true := Eq.refl true

private theorem margin1396 : marginCheck 14 (adjData adj1396) scaled1396.toList = true := Eq.refl true

private def vertices1396 : Vector code1396.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1396.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1396.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1396.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1396.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1396.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1396.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1396.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1396.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1396.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1396.extra 4))⟩]

private def edges1396 : List (code1396.Vertex × code1396.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1396.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1396.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1396.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1396.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1396.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1396.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1396.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1396.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1396.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1396.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1396.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1396.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1396.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1396.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1396.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1396.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1396.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1396.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1396.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1396.extra 4))⟩, Sum.inl 3)]

private theorem increasing1396 : MostafaCompact.increasing (vertices1396.toList.map (vertexKey code1396)) = true := Eq.refl true

private theorem verticesChecked1396 : (letI := codeOrder code1396; vertexVector code1396.Vertex) = vertices1396 :=
  vertexVector_of_increasing code1396 vertices1396 increasing1396

private theorem edgesChecked1396 : ((orderedEdges code1396) == edges1396) = true := Eq.refl true

private theorem adjRaw1396 : ((predecessorsFrom code1396 vertices1396 edges1396).toList == adj1396.toList) = true := Eq.refl true

private theorem adjChecked1396 : (letI := codeOrder code1396; indexedPredecessors code1396.graph) = adj1396 := by
  rw [← predecessorsFrom_eq, verticesChecked1396, beq_iff_eq.mp edgesChecked1396]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1396)

private theorem serial1396 : serialCode code1396 = [20, 288, 304, 563, 563] := Eq.refl [20, 288, 304, 563, 563]

private theorem decoded1396 : decodeKey 4 [20, 288, 304, 563, 563] = some code1396 := by
  rw [← serial1396]
  exact decodeKey_serial code1396 (by decide) (by decide +kernel)

private def code1397 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 0, 5].get⟩

private def adj1397 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 5, 9], [4, 7, 13], [3, 8], [2, 5], [2, 6], [4, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1397 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (3, 1), (6, 1), (4, 1), (7, 1), (8, 1), (9, 1), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (2, 1), (5, 1), (3, 1), (6, 1), (7, 1), (8, 1), (8, 2), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (4, 2), (1, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (3, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 1), (2, 1), (6, 2), (3, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1397 : Vector Nat 14 := #v[0, 24, 83, 44, 64, 39, 60, 18, 72, 32, 18, 6, 8, 22]

private theorem bfs1397 : bfsCheck 14 (adjData adj1397) (witnessData witness1397) = true := Eq.refl true

private theorem scores1397 : scoresCheck 14 2 (witnessData witness1397) scaled1397.toList = true := Eq.refl true

private theorem margin1397 : marginCheck 14 (adjData adj1397) scaled1397.toList = true := Eq.refl true

private def vertices1397 : Vector code1397.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1397.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1397.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1397.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1397.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1397.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1397.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1397.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1397.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1397.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1397.extra 4))⟩]

private def edges1397 : List (code1397.Vertex × code1397.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1397.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1397.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1397.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1397.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1397.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1397.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1397.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1397.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1397.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1397.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1397.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1397.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1397.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1397.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1397.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1397.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1397.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1397.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1397.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1397.extra 4))⟩, Sum.inl 3)]

private theorem increasing1397 : MostafaCompact.increasing (vertices1397.toList.map (vertexKey code1397)) = true := Eq.refl true

private theorem verticesChecked1397 : (letI := codeOrder code1397; vertexVector code1397.Vertex) = vertices1397 :=
  vertexVector_of_increasing code1397 vertices1397 increasing1397

private theorem edgesChecked1397 : ((orderedEdges code1397) == edges1397) = true := Eq.refl true

private theorem adjRaw1397 : ((predecessorsFrom code1397 vertices1397 edges1397).toList == adj1397.toList) = true := Eq.refl true

private theorem adjChecked1397 : (letI := codeOrder code1397; indexedPredecessors code1397.graph) = adj1397 := by
  rw [← predecessorsFrom_eq, verticesChecked1397, beq_iff_eq.mp edgesChecked1397]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1397)

private theorem serial1397 : serialCode code1397 = [20, 288, 305, 560, 565] := Eq.refl [20, 288, 305, 560, 565]

private theorem decoded1397 : decodeKey 4 [20, 288, 305, 560, 565] = some code1397 := by
  rw [← serial1397]
  exact decodeKey_serial code1397 (by decide) (by decide +kernel)

private def code1398 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 1, 4].get⟩

private def adj1398 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 9, 10], [7, 9, 13], [3, 8], [2, 5], [2, 6], [4, 5], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1398 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (7, 1), (7, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 1), (2, 1), (6, 2), (3, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1398 : Vector Nat 14 := #v[0, 24, 85, 44, 51, 31, 60, 30, 72, 6, 25, 12, 7, 15]

private theorem bfs1398 : bfsCheck 14 (adjData adj1398) (witnessData witness1398) = true := Eq.refl true

private theorem scores1398 : scoresCheck 14 2 (witnessData witness1398) scaled1398.toList = true := Eq.refl true

private theorem margin1398 : marginCheck 14 (adjData adj1398) scaled1398.toList = true := Eq.refl true

private def vertices1398 : Vector code1398.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1398.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1398.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1398.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1398.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1398.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1398.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1398.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1398.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1398.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1398.extra 4))⟩]

private def edges1398 : List (code1398.Vertex × code1398.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1398.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1398.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1398.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1398.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1398.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1398.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1398.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1398.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1398.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1398.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1398.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1398.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1398.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1398.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1398.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1398.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1398.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1398.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1398.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1398.extra 4))⟩, Sum.inl 3)]

private theorem increasing1398 : MostafaCompact.increasing (vertices1398.toList.map (vertexKey code1398)) = true := Eq.refl true

private theorem verticesChecked1398 : (letI := codeOrder code1398; vertexVector code1398.Vertex) = vertices1398 :=
  vertexVector_of_increasing code1398 vertices1398 increasing1398

private theorem edgesChecked1398 : ((orderedEdges code1398) == edges1398) = true := Eq.refl true

private theorem adjRaw1398 : ((predecessorsFrom code1398 vertices1398 edges1398).toList == adj1398.toList) = true := Eq.refl true

private theorem adjChecked1398 : (letI := codeOrder code1398; indexedPredecessors code1398.graph) = adj1398 := by
  rw [← predecessorsFrom_eq, verticesChecked1398, beq_iff_eq.mp edgesChecked1398]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1398)

private theorem serial1398 : serialCode code1398 = [20, 288, 305, 561, 564] := Eq.refl [20, 288, 305, 561, 564]

private theorem decoded1398 : decodeKey 4 [20, 288, 305, 561, 564] = some code1398 := by
  rw [← serial1398]
  exact decodeKey_serial code1398 (by decide) (by decide +kernel)

private def code1399 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 2, 3].get⟩

private def adj1399 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 9, 11], [7, 10, 13], [3, 8], [2, 5], [2, 6], [4, 10], [5, 9], [4, 12], [11, 13], [5, 12]]

private def witness1399 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (7, 1), (8, 2), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1399 : Vector Nat 14 := #v[0, 24, 86, 44, 51, 31, 60, 31, 72, 11, 6, 18, 6, 8]

private theorem bfs1399 : bfsCheck 14 (adjData adj1399) (witnessData witness1399) = true := Eq.refl true

private theorem scores1399 : scoresCheck 14 2 (witnessData witness1399) scaled1399.toList = true := Eq.refl true

private theorem margin1399 : marginCheck 14 (adjData adj1399) scaled1399.toList = true := Eq.refl true

private def vertices1399 : Vector code1399.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1399.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1399.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1399.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1399.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1399.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1399.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1399.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1399.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1399.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1399.extra 4))⟩]

private def edges1399 : List (code1399.Vertex × code1399.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1399.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1399.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1399.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1399.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1399.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1399.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1399.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1399.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1399.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1399.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1399.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1399.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1399.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1399.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1399.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1399.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1399.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1399.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1399.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1399.extra 4))⟩, Sum.inl 3)]

private theorem increasing1399 : MostafaCompact.increasing (vertices1399.toList.map (vertexKey code1399)) = true := Eq.refl true

private theorem verticesChecked1399 : (letI := codeOrder code1399; vertexVector code1399.Vertex) = vertices1399 :=
  vertexVector_of_increasing code1399 vertices1399 increasing1399

private theorem edgesChecked1399 : ((orderedEdges code1399) == edges1399) = true := Eq.refl true

private theorem adjRaw1399 : ((predecessorsFrom code1399 vertices1399 edges1399).toList == adj1399.toList) = true := Eq.refl true

private theorem adjChecked1399 : (letI := codeOrder code1399; indexedPredecessors code1399.graph) = adj1399 := by
  rw [← predecessorsFrom_eq, verticesChecked1399, beq_iff_eq.mp edgesChecked1399]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1399)

private theorem serial1399 : serialCode code1399 = [20, 288, 305, 562, 563] := Eq.refl [20, 288, 305, 562, 563]

private theorem decoded1399 : decodeKey 4 [20, 288, 305, 562, 563] = some code1399 := by
  rw [← serial1399]
  exact decodeKey_serial code1399 (by decide) (by decide +kernel)

private def code1400 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 2, 0, 4].get⟩

private def adj1400 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 8, 13], [3, 9], [2, 8], [5, 7], [2, 6], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1400 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (4, 1), (7, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 2), (5, 1), (4, 1), (4, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 2), (2, 1), (6, 2), (4, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1400 : Vector Nat 14 := #v[0, 24, 86, 44, 71, 36, 60, 12, 6, 72, 25, 10, 5, 15]

private theorem bfs1400 : bfsCheck 14 (adjData adj1400) (witnessData witness1400) = true := Eq.refl true

private theorem scores1400 : scoresCheck 14 2 (witnessData witness1400) scaled1400.toList = true := Eq.refl true

private theorem margin1400 : marginCheck 14 (adjData adj1400) scaled1400.toList = true := Eq.refl true

private def vertices1400 : Vector code1400.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1400.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1400.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1400.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1400.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1400.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1400.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1400.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1400.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1400.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1400.extra 4))⟩]

private def edges1400 : List (code1400.Vertex × code1400.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1400.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1400.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1400.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1400.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1400.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1400.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1400.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1400.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1400.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1400.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1400.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1400.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1400.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1400.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1400.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1400.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1400.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1400.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1400.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1400.extra 4))⟩, Sum.inl 3)]

private theorem increasing1400 : MostafaCompact.increasing (vertices1400.toList.map (vertexKey code1400)) = true := Eq.refl true

private theorem verticesChecked1400 : (letI := codeOrder code1400; vertexVector code1400.Vertex) = vertices1400 :=
  vertexVector_of_increasing code1400 vertices1400 increasing1400

private theorem edgesChecked1400 : ((orderedEdges code1400) == edges1400) = true := Eq.refl true

private theorem adjRaw1400 : ((predecessorsFrom code1400 vertices1400 edges1400).toList == adj1400.toList) = true := Eq.refl true

private theorem adjChecked1400 : (letI := codeOrder code1400; indexedPredecessors code1400.graph) = adj1400 := by
  rw [← predecessorsFrom_eq, verticesChecked1400, beq_iff_eq.mp edgesChecked1400]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1400)

private theorem serial1400 : serialCode code1400 = [20, 288, 306, 560, 564] := Eq.refl [20, 288, 306, 560, 564]

private theorem decoded1400 : decodeKey 4 [20, 288, 306, 560, 564] = some code1400 := by
  rw [← serial1400]
  exact decodeKey_serial code1400 (by decide) (by decide +kernel)

private def code1401 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 2, 1, 3].get⟩

private def adj1401 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 10, 11], [8, 10, 13], [3, 9], [2, 8], [5, 7], [2, 6], [4, 5], [4, 12], [11, 13], [5, 12]]

private def witness1401 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 2), (3, 1), (6, 1), (7, 1), (4, 1), (7, 1), (7, 1), (8, 1), (9, 3)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 2), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (6, 1), (7, 1), (8, 3)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (5, 1), (6, 1), (7, 3)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (0, 1), (5, 2), (2, 1), (1, 1), (4, 2), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 2), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 2), (4, 1), (3, 1), (4, 3), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (2, 1), (5, 1), (4, 2), (3, 1), (4, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 3), (8, 3), (4, 3), (7, 3), (3, 2), (1, 1), (6, 3), (3, 1), (2, 1), (5, 3), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1401 : Vector Nat 14 := #v[0, 72, 263, 132, 178, 73, 180, 71, 48, 216, 47, 63, 26, 23]

private theorem bfs1401 : bfsCheck 14 (adjData adj1401) (witnessData witness1401) = true := Eq.refl true

private theorem scores1401 : scoresCheck 14 6 (witnessData witness1401) scaled1401.toList = true := Eq.refl true

private theorem margin1401 : marginCheck 14 (adjData adj1401) scaled1401.toList = true := Eq.refl true

private def vertices1401 : Vector code1401.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1401.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1401.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1401.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1401.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1401.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1401.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1401.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1401.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1401.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1401.extra 4))⟩]

private def edges1401 : List (code1401.Vertex × code1401.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1401.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1401.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1401.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1401.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1401.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1401.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1401.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1401.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1401.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1401.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1401.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1401.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1401.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1401.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1401.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1401.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1401.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1401.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1401.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1401.extra 4))⟩, Sum.inl 3)]

private theorem increasing1401 : MostafaCompact.increasing (vertices1401.toList.map (vertexKey code1401)) = true := Eq.refl true

private theorem verticesChecked1401 : (letI := codeOrder code1401; vertexVector code1401.Vertex) = vertices1401 :=
  vertexVector_of_increasing code1401 vertices1401 increasing1401

private theorem edgesChecked1401 : ((orderedEdges code1401) == edges1401) = true := Eq.refl true

private theorem adjRaw1401 : ((predecessorsFrom code1401 vertices1401 edges1401).toList == adj1401.toList) = true := Eq.refl true

private theorem adjChecked1401 : (letI := codeOrder code1401; indexedPredecessors code1401.graph) = adj1401 := by
  rw [← predecessorsFrom_eq, verticesChecked1401, beq_iff_eq.mp edgesChecked1401]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1401)

private theorem serial1401 : serialCode code1401 = [20, 288, 306, 561, 563] := Eq.refl [20, 288, 306, 561, 563]

private theorem decoded1401 : decodeKey 4 [20, 288, 306, 561, 563] = some code1401 := by
  rw [← serial1401]
  exact decodeKey_serial code1401 (by decide) (by decide +kernel)

private def code1402 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 2, 2, 2].get⟩

private def adj1402 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 10, 12], [8, 11, 13], [3, 9], [2, 8], [5, 7], [2, 6], [4, 11], [5, 10], [4, 13], [5, 12]]

private def witness1402 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (4, 1), (7, 1), (8, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (7, 1), (6, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 2), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1402 : Vector Nat 14 := #v[0, 24, 88, 44, 56, 16, 60, 26, 18, 72, 16, 6, 16, 6]

private theorem bfs1402 : bfsCheck 14 (adjData adj1402) (witnessData witness1402) = true := Eq.refl true

private theorem scores1402 : scoresCheck 14 2 (witnessData witness1402) scaled1402.toList = true := Eq.refl true

private theorem margin1402 : marginCheck 14 (adjData adj1402) scaled1402.toList = true := Eq.refl true

private def vertices1402 : Vector code1402.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1402.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1402.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1402.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1402.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1402.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1402.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1402.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1402.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1402.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1402.extra 4))⟩]

private def edges1402 : List (code1402.Vertex × code1402.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1402.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1402.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1402.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1402.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1402.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1402.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1402.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1402.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1402.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1402.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1402.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1402.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1402.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1402.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1402.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1402.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1402.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1402.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1402.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1402.extra 4))⟩, Sum.inl 3)]

private theorem increasing1402 : MostafaCompact.increasing (vertices1402.toList.map (vertexKey code1402)) = true := Eq.refl true

private theorem verticesChecked1402 : (letI := codeOrder code1402; vertexVector code1402.Vertex) = vertices1402 :=
  vertexVector_of_increasing code1402 vertices1402 increasing1402

private theorem edgesChecked1402 : ((orderedEdges code1402) == edges1402) = true := Eq.refl true

private theorem adjRaw1402 : ((predecessorsFrom code1402 vertices1402 edges1402).toList == adj1402.toList) = true := Eq.refl true

private theorem adjChecked1402 : (letI := codeOrder code1402; indexedPredecessors code1402.graph) = adj1402 := by
  rw [← predecessorsFrom_eq, verticesChecked1402, beq_iff_eq.mp edgesChecked1402]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1402)

private theorem serial1402 : serialCode code1402 = [20, 288, 306, 562, 562] := Eq.refl [20, 288, 306, 562, 562]

private theorem decoded1402 : decodeKey 4 [20, 288, 306, 562, 562] = some code1402 := by
  rw [← serial1402]
  exact decodeKey_serial code1402 (by decide) (by decide +kernel)

private def code1403 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 3, 0, 3].get⟩

private def adj1403 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 11], [4, 9, 13], [3, 10], [2, 8], [7, 9], [5, 8], [2, 6], [4, 12], [11, 13], [5, 12]]

private def witness1403 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (8, 2), (4, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (7, 2), (3, 1), (6, 1), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (2, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1403 : Vector Nat 14 := #v[0, 24, 90, 44, 66, 36, 60, 20, 10, 10, 72, 16, 2, 6]

private theorem bfs1403 : bfsCheck 14 (adjData adj1403) (witnessData witness1403) = true := Eq.refl true

private theorem scores1403 : scoresCheck 14 2 (witnessData witness1403) scaled1403.toList = true := Eq.refl true

private theorem margin1403 : marginCheck 14 (adjData adj1403) scaled1403.toList = true := Eq.refl true

private def vertices1403 : Vector code1403.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1403.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1403.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1403.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1403.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1403.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1403.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1403.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1403.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1403.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1403.extra 4))⟩]

private def edges1403 : List (code1403.Vertex × code1403.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1403.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1403.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1403.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1403.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1403.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1403.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1403.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1403.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1403.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1403.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1403.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1403.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1403.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1403.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1403.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1403.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1403.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1403.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1403.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1403.extra 4))⟩, Sum.inl 3)]

private theorem increasing1403 : MostafaCompact.increasing (vertices1403.toList.map (vertexKey code1403)) = true := Eq.refl true

private theorem verticesChecked1403 : (letI := codeOrder code1403; vertexVector code1403.Vertex) = vertices1403 :=
  vertexVector_of_increasing code1403 vertices1403 increasing1403

private theorem edgesChecked1403 : ((orderedEdges code1403) == edges1403) = true := Eq.refl true

private theorem adjRaw1403 : ((predecessorsFrom code1403 vertices1403 edges1403).toList == adj1403.toList) = true := Eq.refl true

private theorem adjChecked1403 : (letI := codeOrder code1403; indexedPredecessors code1403.graph) = adj1403 := by
  rw [← predecessorsFrom_eq, verticesChecked1403, beq_iff_eq.mp edgesChecked1403]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1403)

private theorem serial1403 : serialCode code1403 = [20, 288, 307, 560, 563] := Eq.refl [20, 288, 307, 560, 563]

private theorem decoded1403 : decodeKey 4 [20, 288, 307, 560, 563] = some code1403 := by
  rw [← serial1403]
  exact decodeKey_serial code1403 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1392).take 12 = [[19, 290, 307, 561, 561], [20, 288, 304, 560, 566], [20, 288, 304, 561, 565], [20, 288, 304, 562, 564], [20, 288, 304, 563, 563], [20, 288, 305, 560, 565], [20, 288, 305, 561, 564], [20, 288, 305, 562, 563], [20, 288, 306, 560, 564], [20, 288, 306, 561, 563], [20, 288, 306, 562, 562], [20, 288, 307, 560, 563]] :=
  Eq.refl [[19, 290, 307, 561, 561], [20, 288, 304, 560, 566], [20, 288, 304, 561, 565], [20, 288, 304, 562, 564], [20, 288, 304, 563, 563], [20, 288, 305, 560, 565], [20, 288, 305, 561, 564], [20, 288, 305, 562, 563], [20, 288, 306, 560, 564], [20, 288, 306, 561, 563], [20, 288, 306, 562, 562], [20, 288, 307, 560, 563]]

theorem slice1392 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1392 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1392 (MostafaFinal.strict_of_compact code1392 adj1392 witness1392
    scaled1392 2 adjChecked1392.symm bfs1392 scores1392 margin1392)
  (scoresOn_cons decoded1393 (MostafaFinal.strict_of_compact code1393 adj1393 witness1393
    scaled1393 2 adjChecked1393.symm bfs1393 scores1393 margin1393)
  (scoresOn_cons decoded1394 (MostafaFinal.strict_of_compact code1394 adj1394 witness1394
    scaled1394 6 adjChecked1394.symm bfs1394 scores1394 margin1394)
  (scoresOn_cons decoded1395 (MostafaFinal.strict_of_compact code1395 adj1395 witness1395
    scaled1395 2 adjChecked1395.symm bfs1395 scores1395 margin1395)
  (scoresOn_cons decoded1396 (MostafaFinal.strict_of_compact code1396 adj1396 witness1396
    scaled1396 6 adjChecked1396.symm bfs1396 scores1396 margin1396)
  (scoresOn_cons decoded1397 (MostafaFinal.strict_of_compact code1397 adj1397 witness1397
    scaled1397 2 adjChecked1397.symm bfs1397 scores1397 margin1397)
  (scoresOn_cons decoded1398 (MostafaFinal.strict_of_compact code1398 adj1398 witness1398
    scaled1398 2 adjChecked1398.symm bfs1398 scores1398 margin1398)
  (scoresOn_cons decoded1399 (MostafaFinal.strict_of_compact code1399 adj1399 witness1399
    scaled1399 2 adjChecked1399.symm bfs1399 scores1399 margin1399)
  (scoresOn_cons decoded1400 (MostafaFinal.strict_of_compact code1400 adj1400 witness1400
    scaled1400 2 adjChecked1400.symm bfs1400 scores1400 margin1400)
  (scoresOn_cons decoded1401 (MostafaFinal.strict_of_compact code1401 adj1401 witness1401
    scaled1401 6 adjChecked1401.symm bfs1401 scores1401 margin1401)
  (scoresOn_cons decoded1402 (MostafaFinal.strict_of_compact code1402 adj1402 witness1402
    scaled1402 2 adjChecked1402.symm bfs1402 scores1402 margin1402)
  (scoresOn_cons decoded1403 (MostafaFinal.strict_of_compact code1403 adj1403 witness1403
    scaled1403 2 adjChecked1403.symm bfs1403 scores1403 margin1403)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1392N12
