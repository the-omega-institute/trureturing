/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1488N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1488 through 1499. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1488N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1488 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 3, 6].get⟩

private def adj1488 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 6, 9], [1, 2], [5, 8, 14], [1, 4], [2, 7], [6, 8], [4, 7], [2, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1488 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1488 : Vector Nat 15 := #v[0, 45, 56, 32, 56, 32, 22, 19, 22, 36, 28, 22, 22, 28, 36]

private theorem bfs1488 : bfsCheck 15 (adjData adj1488) (witnessData witness1488) = true := Eq.refl true

private theorem scores1488 : scoresCheck 15 2 (witnessData witness1488) scaled1488.toList = true := Eq.refl true

private theorem margin1488 : marginCheck 15 (adjData adj1488) scaled1488.toList = true := Eq.refl true

private def vertices1488 : Vector code1488.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1488.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1488.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1488.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1488.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1488.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1488.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1488.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1488.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1488.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1488.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1488.extra 4))⟩]

private def edges1488 : List (code1488.Vertex × code1488.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1488.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1488.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1488.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1488.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1488.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1488.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1488.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1488.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1488.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1488.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1488.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1488.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1488.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1488.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1488.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1488.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1488.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1488.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1488.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1488.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1488.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1488.extra 4))⟩, Sum.inl 3)]

private theorem increasing1488 : MostafaCompact.increasing (vertices1488.toList.map (vertexKey code1488)) = true := Eq.refl true

private theorem verticesChecked1488 : (letI := codeOrder code1488; vertexVector code1488.Vertex) = vertices1488 :=
  vertexVector_of_increasing code1488 vertices1488 increasing1488

private theorem edgesChecked1488 : ((orderedEdges code1488) == edges1488) = true := Eq.refl true

private theorem adjRaw1488 : ((predecessorsFrom code1488 vertices1488 edges1488).toList == adj1488.toList) = true := Eq.refl true

private theorem adjChecked1488 : (letI := codeOrder code1488; indexedPredecessors code1488.graph) = adj1488 := by
  rw [← predecessorsFrom_eq, verticesChecked1488, beq_iff_eq.mp edgesChecked1488]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1488)

private theorem serial1488 : serialCode code1488 = [16, 289, 305, 563, 566] := Eq.refl [16, 289, 305, 563, 566]

private theorem decoded1488 : decodeKey 4 [16, 289, 305, 563, 566] = some code1488 := by
  rw [← serial1488]
  exact decodeKey_serial code1488 (by decide) (by decide +kernel)

private def code1489 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 4, 5].get⟩

private def adj1489 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 6, 10], [1, 2], [5, 9, 14], [1, 4], [2, 7], [6, 8], [7, 9], [4, 8], [2, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1489 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (1, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1489 : Vector Nat 15 := #v[0, 46, 57, 33, 57, 33, 26, 20, 20, 26, 31, 23, 20, 23, 31]

private theorem bfs1489 : bfsCheck 15 (adjData adj1489) (witnessData witness1489) = true := Eq.refl true

private theorem scores1489 : scoresCheck 15 2 (witnessData witness1489) scaled1489.toList = true := Eq.refl true

private theorem margin1489 : marginCheck 15 (adjData adj1489) scaled1489.toList = true := Eq.refl true

private def vertices1489 : Vector code1489.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1489.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1489.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1489.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1489.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1489.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1489.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1489.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1489.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1489.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1489.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1489.extra 4))⟩]

private def edges1489 : List (code1489.Vertex × code1489.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1489.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1489.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1489.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1489.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1489.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1489.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1489.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1489.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1489.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1489.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1489.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1489.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1489.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1489.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1489.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1489.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1489.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1489.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1489.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1489.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1489.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1489.extra 4))⟩, Sum.inl 3)]

private theorem increasing1489 : MostafaCompact.increasing (vertices1489.toList.map (vertexKey code1489)) = true := Eq.refl true

private theorem verticesChecked1489 : (letI := codeOrder code1489; vertexVector code1489.Vertex) = vertices1489 :=
  vertexVector_of_increasing code1489 vertices1489 increasing1489

private theorem edgesChecked1489 : ((orderedEdges code1489) == edges1489) = true := Eq.refl true

private theorem adjRaw1489 : ((predecessorsFrom code1489 vertices1489 edges1489).toList == adj1489.toList) = true := Eq.refl true

private theorem adjChecked1489 : (letI := codeOrder code1489; indexedPredecessors code1489.graph) = adj1489 := by
  rw [← predecessorsFrom_eq, verticesChecked1489, beq_iff_eq.mp edgesChecked1489]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1489)

private theorem serial1489 : serialCode code1489 = [16, 289, 305, 564, 565] := Eq.refl [16, 289, 305, 564, 565]

private theorem decoded1489 : decodeKey 4 [16, 289, 305, 564, 565] = some code1489 := by
  rw [← serial1489]
  exact decodeKey_serial code1489 (by decide) (by decide +kernel)

private def code1490 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 0, 8].get⟩

private def adj1490 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 6, 14], [1, 6], [4, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1490 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (7, 3), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 2), (7, 3), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 3), (7, 3), (5, 2), (6, 2), (4, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1490 : Vector Nat 15 := #v[0, 101, 228, 106, 210, 43, 74, 140, 110, 80, 55, 53, 76, 106, 136]

private theorem bfs1490 : bfsCheck 15 (adjData adj1490) (witnessData witness1490) = true := Eq.refl true

private theorem scores1490 : scoresCheck 15 6 (witnessData witness1490) scaled1490.toList = true := Eq.refl true

private theorem margin1490 : marginCheck 15 (adjData adj1490) scaled1490.toList = true := Eq.refl true

private def vertices1490 : Vector code1490.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1490.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1490.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1490.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1490.extra 4))⟩]

private def edges1490 : List (code1490.Vertex × code1490.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1490.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1490.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1490.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1490.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1490.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1490.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1490.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1490.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1490.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1490.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1490.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1490.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1490.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1490.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1490.extra 4))⟩, Sum.inl 3)]

private theorem increasing1490 : MostafaCompact.increasing (vertices1490.toList.map (vertexKey code1490)) = true := Eq.refl true

private theorem verticesChecked1490 : (letI := codeOrder code1490; vertexVector code1490.Vertex) = vertices1490 :=
  vertexVector_of_increasing code1490 vertices1490 increasing1490

private theorem edgesChecked1490 : ((orderedEdges code1490) == edges1490) = true := Eq.refl true

private theorem adjRaw1490 : ((predecessorsFrom code1490 vertices1490 edges1490).toList == adj1490.toList) = true := Eq.refl true

private theorem adjChecked1490 : (letI := codeOrder code1490; indexedPredecessors code1490.graph) = adj1490 := by
  rw [← predecessorsFrom_eq, verticesChecked1490, beq_iff_eq.mp edgesChecked1490]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1490)

private theorem serial1490 : serialCode code1490 = [16, 289, 306, 560, 568] := Eq.refl [16, 289, 306, 560, 568]

private theorem decoded1490 : decodeKey 4 [16, 289, 306, 560, 568] = some code1490 := by
  rw [← serial1490]
  exact decodeKey_serial code1490 (by decide) (by decide +kernel)

private def code1491 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 1, 7].get⟩

private def adj1491 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [6, 7, 14], [1, 6], [4, 5], [2, 4], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1491 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 1), (6, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (6, 1), (5, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 2), (6, 2), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1491 : Vector Nat 15 := #v[0, 38, 65, 32, 61, 22, 28, 30, 42, 32, 23, 18, 21, 30, 40]

private theorem bfs1491 : bfsCheck 15 (adjData adj1491) (witnessData witness1491) = true := Eq.refl true

private theorem scores1491 : scoresCheck 15 2 (witnessData witness1491) scaled1491.toList = true := Eq.refl true

private theorem margin1491 : marginCheck 15 (adjData adj1491) scaled1491.toList = true := Eq.refl true

private def vertices1491 : Vector code1491.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1491.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1491.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1491.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1491.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1491.extra 4))⟩]

private def edges1491 : List (code1491.Vertex × code1491.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1491.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1491.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1491.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1491.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1491.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1491.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1491.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1491.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1491.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1491.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1491.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1491.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1491.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1491.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1491.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1491.extra 4))⟩, Sum.inl 3)]

private theorem increasing1491 : MostafaCompact.increasing (vertices1491.toList.map (vertexKey code1491)) = true := Eq.refl true

private theorem verticesChecked1491 : (letI := codeOrder code1491; vertexVector code1491.Vertex) = vertices1491 :=
  vertexVector_of_increasing code1491 vertices1491 increasing1491

private theorem edgesChecked1491 : ((orderedEdges code1491) == edges1491) = true := Eq.refl true

private theorem adjRaw1491 : ((predecessorsFrom code1491 vertices1491 edges1491).toList == adj1491.toList) = true := Eq.refl true

private theorem adjChecked1491 : (letI := codeOrder code1491; indexedPredecessors code1491.graph) = adj1491 := by
  rw [← predecessorsFrom_eq, verticesChecked1491, beq_iff_eq.mp edgesChecked1491]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1491)

private theorem serial1491 : serialCode code1491 = [16, 289, 306, 561, 567] := Eq.refl [16, 289, 306, 561, 567]

private theorem decoded1491 : decodeKey 4 [16, 289, 306, 561, 567] = some code1491 := by
  rw [← serial1491]
  exact decodeKey_serial code1491 (by decide) (by decide +kernel)

private def code1492 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 2, 6].get⟩

private def adj1492 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 8, 14], [1, 6], [4, 5], [2, 8], [4, 7], [2, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1492 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 3), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (6, 2), (5, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 2), (6, 3), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1492 : Vector Nat 15 := #v[0, 130, 182, 104, 170, 82, 92, 76, 73, 111, 83, 64, 61, 77, 105]

private theorem bfs1492 : bfsCheck 15 (adjData adj1492) (witnessData witness1492) = true := Eq.refl true

private theorem scores1492 : scoresCheck 15 6 (witnessData witness1492) scaled1492.toList = true := Eq.refl true

private theorem margin1492 : marginCheck 15 (adjData adj1492) scaled1492.toList = true := Eq.refl true

private def vertices1492 : Vector code1492.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1492.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1492.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1492.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1492.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1492.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1492.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1492.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1492.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1492.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1492.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1492.extra 4))⟩]

private def edges1492 : List (code1492.Vertex × code1492.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1492.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1492.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1492.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1492.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1492.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1492.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1492.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1492.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1492.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1492.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1492.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1492.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1492.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1492.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1492.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1492.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1492.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1492.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1492.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1492.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1492.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1492.extra 4))⟩, Sum.inl 3)]

private theorem increasing1492 : MostafaCompact.increasing (vertices1492.toList.map (vertexKey code1492)) = true := Eq.refl true

private theorem verticesChecked1492 : (letI := codeOrder code1492; vertexVector code1492.Vertex) = vertices1492 :=
  vertexVector_of_increasing code1492 vertices1492 increasing1492

private theorem edgesChecked1492 : ((orderedEdges code1492) == edges1492) = true := Eq.refl true

private theorem adjRaw1492 : ((predecessorsFrom code1492 vertices1492 edges1492).toList == adj1492.toList) = true := Eq.refl true

private theorem adjChecked1492 : (letI := codeOrder code1492; indexedPredecessors code1492.graph) = adj1492 := by
  rw [← predecessorsFrom_eq, verticesChecked1492, beq_iff_eq.mp edgesChecked1492]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1492)

private theorem serial1492 : serialCode code1492 = [16, 289, 306, 562, 566] := Eq.refl [16, 289, 306, 562, 566]

private theorem decoded1492 : decodeKey 4 [16, 289, 306, 562, 566] = some code1492 := by
  rw [← serial1492]
  exact decodeKey_serial code1492 (by decide) (by decide +kernel)

private def code1493 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 3, 5].get⟩

private def adj1493 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 7, 10], [1, 2], [6, 9, 14], [1, 6], [4, 5], [2, 8], [7, 9], [4, 8], [2, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1493 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 2), (5, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1493 : Vector Nat 15 := #v[0, 46, 58, 36, 54, 30, 32, 24, 20, 22, 32, 24, 20, 22, 30]

private theorem bfs1493 : bfsCheck 15 (adjData adj1493) (witnessData witness1493) = true := Eq.refl true

private theorem scores1493 : scoresCheck 15 2 (witnessData witness1493) scaled1493.toList = true := Eq.refl true

private theorem margin1493 : marginCheck 15 (adjData adj1493) scaled1493.toList = true := Eq.refl true

private def vertices1493 : Vector code1493.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1493.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1493.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1493.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1493.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1493.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1493.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1493.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1493.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1493.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1493.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1493.extra 4))⟩]

private def edges1493 : List (code1493.Vertex × code1493.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1493.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1493.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1493.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1493.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1493.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1493.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1493.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1493.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1493.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1493.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1493.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1493.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1493.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1493.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1493.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1493.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1493.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1493.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1493.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1493.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1493.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1493.extra 4))⟩, Sum.inl 3)]

private theorem increasing1493 : MostafaCompact.increasing (vertices1493.toList.map (vertexKey code1493)) = true := Eq.refl true

private theorem verticesChecked1493 : (letI := codeOrder code1493; vertexVector code1493.Vertex) = vertices1493 :=
  vertexVector_of_increasing code1493 vertices1493 increasing1493

private theorem edgesChecked1493 : ((orderedEdges code1493) == edges1493) = true := Eq.refl true

private theorem adjRaw1493 : ((predecessorsFrom code1493 vertices1493 edges1493).toList == adj1493.toList) = true := Eq.refl true

private theorem adjChecked1493 : (letI := codeOrder code1493; indexedPredecessors code1493.graph) = adj1493 := by
  rw [← predecessorsFrom_eq, verticesChecked1493, beq_iff_eq.mp edgesChecked1493]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1493)

private theorem serial1493 : serialCode code1493 = [16, 289, 306, 563, 565] := Eq.refl [16, 289, 306, 563, 565]

private theorem decoded1493 : decodeKey 4 [16, 289, 306, 563, 565] = some code1493 := by
  rw [← serial1493]
  exact decodeKey_serial code1493 (by decide) (by decide +kernel)

private def code1494 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 4, 4].get⟩

private def adj1494 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 7, 11], [1, 2], [6, 10, 14], [1, 6], [4, 5], [2, 8], [7, 9], [8, 10], [4, 9], [2, 12], [11, 13], [12, 14], [4, 13]]

private def witness1494 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 3), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (5, 3), (4, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1494 : Vector Nat 15 := #v[0, 140, 174, 110, 162, 92, 98, 83, 65, 62, 77, 83, 65, 62, 77]

private theorem bfs1494 : bfsCheck 15 (adjData adj1494) (witnessData witness1494) = true := Eq.refl true

private theorem scores1494 : scoresCheck 15 6 (witnessData witness1494) scaled1494.toList = true := Eq.refl true

private theorem margin1494 : marginCheck 15 (adjData adj1494) scaled1494.toList = true := Eq.refl true

private def vertices1494 : Vector code1494.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1494.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1494.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1494.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1494.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1494.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1494.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1494.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1494.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1494.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1494.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1494.extra 4))⟩]

private def edges1494 : List (code1494.Vertex × code1494.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1494.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1494.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1494.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1494.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1494.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1494.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1494.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1494.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1494.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1494.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1494.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1494.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1494.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1494.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1494.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1494.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1494.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1494.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1494.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1494.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1494.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1494.extra 4))⟩, Sum.inl 3)]

private theorem increasing1494 : MostafaCompact.increasing (vertices1494.toList.map (vertexKey code1494)) = true := Eq.refl true

private theorem verticesChecked1494 : (letI := codeOrder code1494; vertexVector code1494.Vertex) = vertices1494 :=
  vertexVector_of_increasing code1494 vertices1494 increasing1494

private theorem edgesChecked1494 : ((orderedEdges code1494) == edges1494) = true := Eq.refl true

private theorem adjRaw1494 : ((predecessorsFrom code1494 vertices1494 edges1494).toList == adj1494.toList) = true := Eq.refl true

private theorem adjChecked1494 : (letI := codeOrder code1494; indexedPredecessors code1494.graph) = adj1494 := by
  rw [← predecessorsFrom_eq, verticesChecked1494, beq_iff_eq.mp edgesChecked1494]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1494)

private theorem serial1494 : serialCode code1494 = [16, 289, 306, 564, 564] := Eq.refl [16, 289, 306, 564, 564]

private theorem decoded1494 : decodeKey 4 [16, 289, 306, 564, 564] = some code1494 := by
  rw [← serial1494]
  exact decodeKey_serial code1494 (by decide) (by decide +kernel)

private def code1495 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 0, 7].get⟩

private def adj1495 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 7, 14], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1495 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1495 : Vector Nat 15 := #v[0, 39, 81, 45, 71, 10, 15, 27, 43, 31, 19, 12, 17, 29, 41]

private theorem bfs1495 : bfsCheck 15 (adjData adj1495) (witnessData witness1495) = true := Eq.refl true

private theorem scores1495 : scoresCheck 15 2 (witnessData witness1495) scaled1495.toList = true := Eq.refl true

private theorem margin1495 : marginCheck 15 (adjData adj1495) scaled1495.toList = true := Eq.refl true

private def vertices1495 : Vector code1495.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1495.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1495.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1495.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1495.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1495.extra 4))⟩]

private def edges1495 : List (code1495.Vertex × code1495.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1495.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1495.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1495.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1495.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1495.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1495.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1495.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1495.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1495.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1495.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1495.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1495.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1495.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1495.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1495.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1495.extra 4))⟩, Sum.inl 3)]

private theorem increasing1495 : MostafaCompact.increasing (vertices1495.toList.map (vertexKey code1495)) = true := Eq.refl true

private theorem verticesChecked1495 : (letI := codeOrder code1495; vertexVector code1495.Vertex) = vertices1495 :=
  vertexVector_of_increasing code1495 vertices1495 increasing1495

private theorem edgesChecked1495 : ((orderedEdges code1495) == edges1495) = true := Eq.refl true

private theorem adjRaw1495 : ((predecessorsFrom code1495 vertices1495 edges1495).toList == adj1495.toList) = true := Eq.refl true

private theorem adjChecked1495 : (letI := codeOrder code1495; indexedPredecessors code1495.graph) = adj1495 := by
  rw [← predecessorsFrom_eq, verticesChecked1495, beq_iff_eq.mp edgesChecked1495]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1495)

private theorem serial1495 : serialCode code1495 = [16, 289, 307, 560, 567] := Eq.refl [16, 289, 307, 560, 567]

private theorem decoded1495 : decodeKey 4 [16, 289, 307, 560, 567] = some code1495 := by
  rw [← serial1495]
  exact decodeKey_serial code1495 (by decide) (by decide +kernel)

private def code1496 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 1, 6].get⟩

private def adj1496 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [7, 8, 14], [1, 6], [5, 7], [4, 6], [2, 4], [2, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1496 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1496 : Vector Nat 15 := #v[0, 43, 70, 42, 61, 20, 22, 30, 34, 38, 26, 18, 16, 22, 34]

private theorem bfs1496 : bfsCheck 15 (adjData adj1496) (witnessData witness1496) = true := Eq.refl true

private theorem scores1496 : scoresCheck 15 2 (witnessData witness1496) scaled1496.toList = true := Eq.refl true

private theorem margin1496 : marginCheck 15 (adjData adj1496) scaled1496.toList = true := Eq.refl true

private def vertices1496 : Vector code1496.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1496.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1496.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1496.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1496.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1496.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1496.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1496.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1496.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1496.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1496.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1496.extra 4))⟩]

private def edges1496 : List (code1496.Vertex × code1496.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1496.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1496.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1496.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1496.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1496.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1496.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1496.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1496.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1496.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1496.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1496.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1496.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1496.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1496.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1496.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1496.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1496.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1496.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1496.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1496.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1496.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1496.extra 4))⟩, Sum.inl 3)]

private theorem increasing1496 : MostafaCompact.increasing (vertices1496.toList.map (vertexKey code1496)) = true := Eq.refl true

private theorem verticesChecked1496 : (letI := codeOrder code1496; vertexVector code1496.Vertex) = vertices1496 :=
  vertexVector_of_increasing code1496 vertices1496 increasing1496

private theorem edgesChecked1496 : ((orderedEdges code1496) == edges1496) = true := Eq.refl true

private theorem adjRaw1496 : ((predecessorsFrom code1496 vertices1496 edges1496).toList == adj1496.toList) = true := Eq.refl true

private theorem adjChecked1496 : (letI := codeOrder code1496; indexedPredecessors code1496.graph) = adj1496 := by
  rw [← predecessorsFrom_eq, verticesChecked1496, beq_iff_eq.mp edgesChecked1496]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1496)

private theorem serial1496 : serialCode code1496 = [16, 289, 307, 561, 566] := Eq.refl [16, 289, 307, 561, 566]

private theorem decoded1496 : decodeKey 4 [16, 289, 307, 561, 566] = some code1496 := by
  rw [← serial1496]
  exact decodeKey_serial code1496 (by decide) (by decide +kernel)

private def code1497 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 2, 5].get⟩

private def adj1497 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 8, 10], [1, 2], [7, 9, 14], [1, 6], [5, 7], [4, 6], [2, 9], [4, 8], [2, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1497 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1497 : Vector Nat 15 := #v[0, 46, 62, 40, 54, 27, 27, 32, 26, 24, 32, 23, 19, 20, 28]

private theorem bfs1497 : bfsCheck 15 (adjData adj1497) (witnessData witness1497) = true := Eq.refl true

private theorem scores1497 : scoresCheck 15 2 (witnessData witness1497) scaled1497.toList = true := Eq.refl true

private theorem margin1497 : marginCheck 15 (adjData adj1497) scaled1497.toList = true := Eq.refl true

private def vertices1497 : Vector code1497.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1497.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1497.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1497.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1497.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1497.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1497.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1497.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1497.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1497.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1497.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1497.extra 4))⟩]

private def edges1497 : List (code1497.Vertex × code1497.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1497.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1497.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1497.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1497.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1497.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1497.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1497.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1497.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1497.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1497.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1497.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1497.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1497.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1497.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1497.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1497.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1497.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1497.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1497.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1497.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1497.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1497.extra 4))⟩, Sum.inl 3)]

private theorem increasing1497 : MostafaCompact.increasing (vertices1497.toList.map (vertexKey code1497)) = true := Eq.refl true

private theorem verticesChecked1497 : (letI := codeOrder code1497; vertexVector code1497.Vertex) = vertices1497 :=
  vertexVector_of_increasing code1497 vertices1497 increasing1497

private theorem edgesChecked1497 : ((orderedEdges code1497) == edges1497) = true := Eq.refl true

private theorem adjRaw1497 : ((predecessorsFrom code1497 vertices1497 edges1497).toList == adj1497.toList) = true := Eq.refl true

private theorem adjChecked1497 : (letI := codeOrder code1497; indexedPredecessors code1497.graph) = adj1497 := by
  rw [← predecessorsFrom_eq, verticesChecked1497, beq_iff_eq.mp edgesChecked1497]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1497)

private theorem serial1497 : serialCode code1497 = [16, 289, 307, 562, 565] := Eq.refl [16, 289, 307, 562, 565]

private theorem decoded1497 : decodeKey 4 [16, 289, 307, 562, 565] = some code1497 := by
  rw [← serial1497]
  exact decodeKey_serial code1497 (by decide) (by decide +kernel)

private def code1498 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 3, 4].get⟩

private def adj1498 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 8, 11], [1, 2], [7, 10, 14], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [4, 9], [2, 12], [11, 13], [12, 14], [4, 13]]

private def witness1498 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 2), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1498 : Vector Nat 15 := #v[0, 48, 59, 41, 51, 29, 29, 33, 25, 21, 22, 28, 22, 20, 24]

private theorem bfs1498 : bfsCheck 15 (adjData adj1498) (witnessData witness1498) = true := Eq.refl true

private theorem scores1498 : scoresCheck 15 2 (witnessData witness1498) scaled1498.toList = true := Eq.refl true

private theorem margin1498 : marginCheck 15 (adjData adj1498) scaled1498.toList = true := Eq.refl true

private def vertices1498 : Vector code1498.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1498.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1498.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1498.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1498.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1498.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1498.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1498.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1498.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1498.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1498.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1498.extra 4))⟩]

private def edges1498 : List (code1498.Vertex × code1498.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1498.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1498.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1498.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1498.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1498.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1498.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1498.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1498.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1498.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1498.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1498.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1498.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1498.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1498.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1498.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1498.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1498.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1498.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1498.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1498.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1498.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1498.extra 4))⟩, Sum.inl 3)]

private theorem increasing1498 : MostafaCompact.increasing (vertices1498.toList.map (vertexKey code1498)) = true := Eq.refl true

private theorem verticesChecked1498 : (letI := codeOrder code1498; vertexVector code1498.Vertex) = vertices1498 :=
  vertexVector_of_increasing code1498 vertices1498 increasing1498

private theorem edgesChecked1498 : ((orderedEdges code1498) == edges1498) = true := Eq.refl true

private theorem adjRaw1498 : ((predecessorsFrom code1498 vertices1498 edges1498).toList == adj1498.toList) = true := Eq.refl true

private theorem adjChecked1498 : (letI := codeOrder code1498; indexedPredecessors code1498.graph) = adj1498 := by
  rw [← predecessorsFrom_eq, verticesChecked1498, beq_iff_eq.mp edgesChecked1498]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1498)

private theorem serial1498 : serialCode code1498 = [16, 289, 307, 563, 564] := Eq.refl [16, 289, 307, 563, 564]

private theorem decoded1498 : decodeKey 4 [16, 289, 307, 563, 564] = some code1498 := by
  rw [← serial1498]
  exact decodeKey_serial code1498 (by decide) (by decide +kernel)

private def code1499 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 0, 6].get⟩

private def adj1499 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 8, 14], [1, 6], [5, 7], [6, 8], [4, 7], [2, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1499 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 3), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (6, 1), (7, 3), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (7, 3), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1499 : Vector Nat 15 := #v[0, 141, 245, 150, 218, 50, 44, 66, 99, 114, 72, 38, 35, 66, 108]

private theorem bfs1499 : bfsCheck 15 (adjData adj1499) (witnessData witness1499) = true := Eq.refl true

private theorem scores1499 : scoresCheck 15 6 (witnessData witness1499) scaled1499.toList = true := Eq.refl true

private theorem margin1499 : marginCheck 15 (adjData adj1499) scaled1499.toList = true := Eq.refl true

private def vertices1499 : Vector code1499.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1499.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1499.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1499.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1499.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1499.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1499.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1499.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1499.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1499.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1499.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1499.extra 4))⟩]

private def edges1499 : List (code1499.Vertex × code1499.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1499.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1499.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1499.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1499.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1499.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1499.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1499.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1499.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1499.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1499.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1499.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1499.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1499.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1499.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1499.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1499.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1499.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1499.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1499.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1499.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1499.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1499.extra 4))⟩, Sum.inl 3)]

private theorem increasing1499 : MostafaCompact.increasing (vertices1499.toList.map (vertexKey code1499)) = true := Eq.refl true

private theorem verticesChecked1499 : (letI := codeOrder code1499; vertexVector code1499.Vertex) = vertices1499 :=
  vertexVector_of_increasing code1499 vertices1499 increasing1499

private theorem edgesChecked1499 : ((orderedEdges code1499) == edges1499) = true := Eq.refl true

private theorem adjRaw1499 : ((predecessorsFrom code1499 vertices1499 edges1499).toList == adj1499.toList) = true := Eq.refl true

private theorem adjChecked1499 : (letI := codeOrder code1499; indexedPredecessors code1499.graph) = adj1499 := by
  rw [← predecessorsFrom_eq, verticesChecked1499, beq_iff_eq.mp edgesChecked1499]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1499)

private theorem serial1499 : serialCode code1499 = [16, 289, 308, 560, 566] := Eq.refl [16, 289, 308, 560, 566]

private theorem decoded1499 : decodeKey 4 [16, 289, 308, 560, 566] = some code1499 := by
  rw [← serial1499]
  exact decodeKey_serial code1499 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1488).take 12 = [[16, 289, 305, 563, 566], [16, 289, 305, 564, 565], [16, 289, 306, 560, 568], [16, 289, 306, 561, 567], [16, 289, 306, 562, 566], [16, 289, 306, 563, 565], [16, 289, 306, 564, 564], [16, 289, 307, 560, 567], [16, 289, 307, 561, 566], [16, 289, 307, 562, 565], [16, 289, 307, 563, 564], [16, 289, 308, 560, 566]] :=
  Eq.refl [[16, 289, 305, 563, 566], [16, 289, 305, 564, 565], [16, 289, 306, 560, 568], [16, 289, 306, 561, 567], [16, 289, 306, 562, 566], [16, 289, 306, 563, 565], [16, 289, 306, 564, 564], [16, 289, 307, 560, 567], [16, 289, 307, 561, 566], [16, 289, 307, 562, 565], [16, 289, 307, 563, 564], [16, 289, 308, 560, 566]]

theorem slice1488 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1488 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1488 (MostafaFinal.strict_of_compact code1488 adj1488 witness1488
    scaled1488 2 adjChecked1488.symm bfs1488 scores1488 margin1488)
  (scoresOn_cons decoded1489 (MostafaFinal.strict_of_compact code1489 adj1489 witness1489
    scaled1489 2 adjChecked1489.symm bfs1489 scores1489 margin1489)
  (scoresOn_cons decoded1490 (MostafaFinal.strict_of_compact code1490 adj1490 witness1490
    scaled1490 6 adjChecked1490.symm bfs1490 scores1490 margin1490)
  (scoresOn_cons decoded1491 (MostafaFinal.strict_of_compact code1491 adj1491 witness1491
    scaled1491 2 adjChecked1491.symm bfs1491 scores1491 margin1491)
  (scoresOn_cons decoded1492 (MostafaFinal.strict_of_compact code1492 adj1492 witness1492
    scaled1492 6 adjChecked1492.symm bfs1492 scores1492 margin1492)
  (scoresOn_cons decoded1493 (MostafaFinal.strict_of_compact code1493 adj1493 witness1493
    scaled1493 2 adjChecked1493.symm bfs1493 scores1493 margin1493)
  (scoresOn_cons decoded1494 (MostafaFinal.strict_of_compact code1494 adj1494 witness1494
    scaled1494 6 adjChecked1494.symm bfs1494 scores1494 margin1494)
  (scoresOn_cons decoded1495 (MostafaFinal.strict_of_compact code1495 adj1495 witness1495
    scaled1495 2 adjChecked1495.symm bfs1495 scores1495 margin1495)
  (scoresOn_cons decoded1496 (MostafaFinal.strict_of_compact code1496 adj1496 witness1496
    scaled1496 2 adjChecked1496.symm bfs1496 scores1496 margin1496)
  (scoresOn_cons decoded1497 (MostafaFinal.strict_of_compact code1497 adj1497 witness1497
    scaled1497 2 adjChecked1497.symm bfs1497 scores1497 margin1497)
  (scoresOn_cons decoded1498 (MostafaFinal.strict_of_compact code1498 adj1498 witness1498
    scaled1498 2 adjChecked1498.symm bfs1498 scores1498 margin1498)
  (scoresOn_cons decoded1499 (MostafaFinal.strict_of_compact code1499 adj1499 witness1499
    scaled1499 6 adjChecked1499.symm bfs1499 scores1499 margin1499)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1488N12
