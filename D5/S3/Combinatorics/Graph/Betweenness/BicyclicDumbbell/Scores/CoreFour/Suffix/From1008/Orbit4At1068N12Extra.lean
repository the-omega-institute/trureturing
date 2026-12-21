/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1068N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1068 through 1079. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1068N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1068 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 0, 6].get⟩

private def adj1068 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 7], [2, 3], [3, 6, 12], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1068 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 2), (5, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1068 : Vector Nat 13 := #v[0, 22, 42, 46, 24, 46, 24, 29, 19, 10, 10, 19, 29]

private theorem bfs1068 : bfsCheck 13 (adjData adj1068) (witnessData witness1068) = true := Eq.refl true

private theorem scores1068 : scoresCheck 13 2 (witnessData witness1068) scaled1068.toList = true := Eq.refl true

private theorem margin1068 : marginCheck 13 (adjData adj1068) scaled1068.toList = true := Eq.refl true

private def vertices1068 : Vector code1068.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1068.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1068.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1068.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1068.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1068.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1068.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1068.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1068.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1068.extra 4))⟩]

private def edges1068 : List (code1068.Vertex × code1068.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1068.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1068.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1068.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1068.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1068.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1068.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1068.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1068.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1068.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1068.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1068.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1068.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1068.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1068.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1068.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1068.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1068.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1068.extra 4))⟩, Sum.inl 3)]

private theorem increasing1068 : MostafaCompact.increasing (vertices1068.toList.map (vertexKey code1068)) = true := Eq.refl true

private theorem verticesChecked1068 : (letI := codeOrder code1068; vertexVector code1068.Vertex) = vertices1068 :=
  vertexVector_of_increasing code1068 vertices1068 increasing1068

private theorem edgesChecked1068 : ((orderedEdges code1068) == edges1068) = true := Eq.refl true

private theorem adjRaw1068 : ((predecessorsFrom code1068 vertices1068 edges1068).toList == adj1068.toList) = true := Eq.refl true

private theorem adjChecked1068 : (letI := codeOrder code1068; indexedPredecessors code1068.graph) = adj1068 := by
  rw [← predecessorsFrom_eq, verticesChecked1068, beq_iff_eq.mp edgesChecked1068]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1068)

private theorem serial1068 : serialCode code1068 = [17, 289, 305, 560, 566] := Eq.refl [17, 289, 305, 560, 566]

private theorem decoded1068 : decodeKey 4 [17, 289, 305, 560, 566] = some code1068 := by
  rw [← serial1068]
  exact decodeKey_serial code1068 (by decide) (by decide +kernel)

private def code1069 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 1, 5].get⟩

private def adj1069 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [6, 7, 12], [2, 5], [3, 5], [3, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1069 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (5, 3), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1069 : Vector Nat 13 := #v[0, 66, 142, 125, 80, 125, 80, 43, 72, 44, 31, 44, 72]

private theorem bfs1069 : bfsCheck 13 (adjData adj1069) (witnessData witness1069) = true := Eq.refl true

private theorem scores1069 : scoresCheck 13 6 (witnessData witness1069) scaled1069.toList = true := Eq.refl true

private theorem margin1069 : marginCheck 13 (adjData adj1069) scaled1069.toList = true := Eq.refl true

private def vertices1069 : Vector code1069.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1069.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1069.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1069.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1069.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1069.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1069.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1069.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1069.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1069.extra 4))⟩]

private def edges1069 : List (code1069.Vertex × code1069.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1069.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1069.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1069.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1069.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1069.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1069.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1069.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1069.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1069.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1069.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1069.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1069.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1069.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1069.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1069.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1069.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1069.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1069.extra 4))⟩, Sum.inl 3)]

private theorem increasing1069 : MostafaCompact.increasing (vertices1069.toList.map (vertexKey code1069)) = true := Eq.refl true

private theorem verticesChecked1069 : (letI := codeOrder code1069; vertexVector code1069.Vertex) = vertices1069 :=
  vertexVector_of_increasing code1069 vertices1069 increasing1069

private theorem edgesChecked1069 : ((orderedEdges code1069) == edges1069) = true := Eq.refl true

private theorem adjRaw1069 : ((predecessorsFrom code1069 vertices1069 edges1069).toList == adj1069.toList) = true := Eq.refl true

private theorem adjChecked1069 : (letI := codeOrder code1069; indexedPredecessors code1069.graph) = adj1069 := by
  rw [← predecessorsFrom_eq, verticesChecked1069, beq_iff_eq.mp edgesChecked1069]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1069)

private theorem serial1069 : serialCode code1069 = [17, 289, 305, 561, 565] := Eq.refl [17, 289, 305, 561, 565]

private theorem decoded1069 : decodeKey 4 [17, 289, 305, 561, 565] = some code1069 := by
  rw [← serial1069]
  exact decodeKey_serial code1069 (by decide) (by decide +kernel)

private def code1070 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 2, 4].get⟩

private def adj1070 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 8, 12], [2, 5], [3, 8], [5, 7], [3, 10], [9, 11], [10, 12], [5, 11]]

private def witness1070 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1070 : Vector Nat 13 := #v[0, 22, 50, 39, 28, 39, 28, 11, 11, 19, 11, 11, 19]

private theorem bfs1070 : bfsCheck 13 (adjData adj1070) (witnessData witness1070) = true := Eq.refl true

private theorem scores1070 : scoresCheck 13 2 (witnessData witness1070) scaled1070.toList = true := Eq.refl true

private theorem margin1070 : marginCheck 13 (adjData adj1070) scaled1070.toList = true := Eq.refl true

private def vertices1070 : Vector code1070.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1070.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1070.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1070.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1070.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1070.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1070.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1070.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1070.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1070.extra 4))⟩]

private def edges1070 : List (code1070.Vertex × code1070.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1070.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1070.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1070.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1070.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1070.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1070.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1070.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1070.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1070.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1070.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1070.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1070.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1070.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1070.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1070.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1070.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1070.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1070.extra 4))⟩, Sum.inl 3)]

private theorem increasing1070 : MostafaCompact.increasing (vertices1070.toList.map (vertexKey code1070)) = true := Eq.refl true

private theorem verticesChecked1070 : (letI := codeOrder code1070; vertexVector code1070.Vertex) = vertices1070 :=
  vertexVector_of_increasing code1070 vertices1070 increasing1070

private theorem edgesChecked1070 : ((orderedEdges code1070) == edges1070) = true := Eq.refl true

private theorem adjRaw1070 : ((predecessorsFrom code1070 vertices1070 edges1070).toList == adj1070.toList) = true := Eq.refl true

private theorem adjChecked1070 : (letI := codeOrder code1070; indexedPredecessors code1070.graph) = adj1070 := by
  rw [← predecessorsFrom_eq, verticesChecked1070, beq_iff_eq.mp edgesChecked1070]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1070)

private theorem serial1070 : serialCode code1070 = [17, 289, 305, 562, 564] := Eq.refl [17, 289, 305, 562, 564]

private theorem decoded1070 : decodeKey 4 [17, 289, 305, 562, 564] = some code1070 := by
  rw [← serial1070]
  exact decodeKey_serial code1070 (by decide) (by decide +kernel)

private def code1071 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 3, 3].get⟩

private def adj1071 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 10], [2, 3], [6, 9, 12], [2, 5], [3, 8], [7, 9], [5, 8], [3, 11], [10, 12], [5, 11]]

private def witness1071 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 3), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 3), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1071 : Vector Nat 13 := #v[0, 66, 152, 117, 86, 117, 86, 44, 32, 44, 44, 32, 44]

private theorem bfs1071 : bfsCheck 13 (adjData adj1071) (witnessData witness1071) = true := Eq.refl true

private theorem scores1071 : scoresCheck 13 6 (witnessData witness1071) scaled1071.toList = true := Eq.refl true

private theorem margin1071 : marginCheck 13 (adjData adj1071) scaled1071.toList = true := Eq.refl true

private def vertices1071 : Vector code1071.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1071.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1071.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1071.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1071.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1071.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1071.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1071.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1071.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1071.extra 4))⟩]

private def edges1071 : List (code1071.Vertex × code1071.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1071.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1071.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1071.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1071.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1071.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1071.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1071.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1071.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1071.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1071.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1071.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1071.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1071.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1071.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1071.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1071.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1071.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1071.extra 4))⟩, Sum.inl 3)]

private theorem increasing1071 : MostafaCompact.increasing (vertices1071.toList.map (vertexKey code1071)) = true := Eq.refl true

private theorem verticesChecked1071 : (letI := codeOrder code1071; vertexVector code1071.Vertex) = vertices1071 :=
  vertexVector_of_increasing code1071 vertices1071 increasing1071

private theorem edgesChecked1071 : ((orderedEdges code1071) == edges1071) = true := Eq.refl true

private theorem adjRaw1071 : ((predecessorsFrom code1071 vertices1071 edges1071).toList == adj1071.toList) = true := Eq.refl true

private theorem adjChecked1071 : (letI := codeOrder code1071; indexedPredecessors code1071.graph) = adj1071 := by
  rw [← predecessorsFrom_eq, verticesChecked1071, beq_iff_eq.mp edgesChecked1071]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1071)

private theorem serial1071 : serialCode code1071 = [17, 289, 305, 563, 563] := Eq.refl [17, 289, 305, 563, 563]

private theorem decoded1071 : decodeKey 4 [17, 289, 305, 563, 563] = some code1071 := by
  rw [← serial1071]
  exact decodeKey_serial code1071 (by decide) (by decide +kernel)

private def code1072 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 0, 5].get⟩

private def adj1072 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 7, 12], [2, 7], [5, 6], [3, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1072 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1072 : Vector Nat 13 := #v[0, 22, 46, 54, 36, 44, 16, 20, 26, 14, 6, 10, 22]

private theorem bfs1072 : bfsCheck 13 (adjData adj1072) (witnessData witness1072) = true := Eq.refl true

private theorem scores1072 : scoresCheck 13 2 (witnessData witness1072) scaled1072.toList = true := Eq.refl true

private theorem margin1072 : marginCheck 13 (adjData adj1072) scaled1072.toList = true := Eq.refl true

private def vertices1072 : Vector code1072.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1072.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1072.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1072.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1072.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1072.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1072.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1072.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1072.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1072.extra 4))⟩]

private def edges1072 : List (code1072.Vertex × code1072.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1072.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1072.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1072.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1072.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1072.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1072.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1072.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1072.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1072.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1072.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1072.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1072.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1072.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1072.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1072.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1072.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1072.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1072.extra 4))⟩, Sum.inl 3)]

private theorem increasing1072 : MostafaCompact.increasing (vertices1072.toList.map (vertexKey code1072)) = true := Eq.refl true

private theorem verticesChecked1072 : (letI := codeOrder code1072; vertexVector code1072.Vertex) = vertices1072 :=
  vertexVector_of_increasing code1072 vertices1072 increasing1072

private theorem edgesChecked1072 : ((orderedEdges code1072) == edges1072) = true := Eq.refl true

private theorem adjRaw1072 : ((predecessorsFrom code1072 vertices1072 edges1072).toList == adj1072.toList) = true := Eq.refl true

private theorem adjChecked1072 : (letI := codeOrder code1072; indexedPredecessors code1072.graph) = adj1072 := by
  rw [← predecessorsFrom_eq, verticesChecked1072, beq_iff_eq.mp edgesChecked1072]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1072)

private theorem serial1072 : serialCode code1072 = [17, 289, 306, 560, 565] := Eq.refl [17, 289, 306, 560, 565]

private theorem decoded1072 : decodeKey 4 [17, 289, 306, 560, 565] = some code1072 := by
  rw [← serial1072]
  exact decodeKey_serial code1072 (by decide) (by decide +kernel)

private def code1073 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 1, 4].get⟩

private def adj1073 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [7, 8, 12], [2, 7], [5, 6], [3, 5], [3, 10], [9, 11], [10, 12], [5, 11]]

private def witness1073 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1073 : Vector Nat 13 := #v[0, 22, 49, 44, 32, 36, 23, 24, 14, 20, 11, 9, 16]

private theorem bfs1073 : bfsCheck 13 (adjData adj1073) (witnessData witness1073) = true := Eq.refl true

private theorem scores1073 : scoresCheck 13 2 (witnessData witness1073) scaled1073.toList = true := Eq.refl true

private theorem margin1073 : marginCheck 13 (adjData adj1073) scaled1073.toList = true := Eq.refl true

private def vertices1073 : Vector code1073.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1073.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1073.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1073.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1073.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1073.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1073.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1073.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1073.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1073.extra 4))⟩]

private def edges1073 : List (code1073.Vertex × code1073.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1073.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1073.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1073.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1073.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1073.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1073.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1073.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1073.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1073.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1073.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1073.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1073.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1073.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1073.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1073.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1073.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1073.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1073.extra 4))⟩, Sum.inl 3)]

private theorem increasing1073 : MostafaCompact.increasing (vertices1073.toList.map (vertexKey code1073)) = true := Eq.refl true

private theorem verticesChecked1073 : (letI := codeOrder code1073; vertexVector code1073.Vertex) = vertices1073 :=
  vertexVector_of_increasing code1073 vertices1073 increasing1073

private theorem edgesChecked1073 : ((orderedEdges code1073) == edges1073) = true := Eq.refl true

private theorem adjRaw1073 : ((predecessorsFrom code1073 vertices1073 edges1073).toList == adj1073.toList) = true := Eq.refl true

private theorem adjChecked1073 : (letI := codeOrder code1073; indexedPredecessors code1073.graph) = adj1073 := by
  rw [← predecessorsFrom_eq, verticesChecked1073, beq_iff_eq.mp edgesChecked1073]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1073)

private theorem serial1073 : serialCode code1073 = [17, 289, 306, 561, 564] := Eq.refl [17, 289, 306, 561, 564]

private theorem decoded1073 : decodeKey 4 [17, 289, 306, 561, 564] = some code1073 := by
  rw [← serial1073]
  exact decodeKey_serial code1073 (by decide) (by decide +kernel)

private def code1074 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 2, 3].get⟩

private def adj1074 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 10], [2, 3], [7, 9, 12], [2, 7], [5, 6], [3, 9], [5, 8], [3, 11], [10, 12], [5, 11]]

private def witness1074 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1074 : Vector Nat 13 := #v[0, 22, 51, 41, 33, 33, 25, 25, 13, 11, 16, 10, 12]

private theorem bfs1074 : bfsCheck 13 (adjData adj1074) (witnessData witness1074) = true := Eq.refl true

private theorem scores1074 : scoresCheck 13 2 (witnessData witness1074) scaled1074.toList = true := Eq.refl true

private theorem margin1074 : marginCheck 13 (adjData adj1074) scaled1074.toList = true := Eq.refl true

private def vertices1074 : Vector code1074.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1074.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1074.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1074.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1074.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1074.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1074.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1074.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1074.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1074.extra 4))⟩]

private def edges1074 : List (code1074.Vertex × code1074.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1074.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1074.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1074.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1074.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1074.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1074.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1074.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1074.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1074.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1074.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1074.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1074.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1074.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1074.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1074.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1074.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1074.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1074.extra 4))⟩, Sum.inl 3)]

private theorem increasing1074 : MostafaCompact.increasing (vertices1074.toList.map (vertexKey code1074)) = true := Eq.refl true

private theorem verticesChecked1074 : (letI := codeOrder code1074; vertexVector code1074.Vertex) = vertices1074 :=
  vertexVector_of_increasing code1074 vertices1074 increasing1074

private theorem edgesChecked1074 : ((orderedEdges code1074) == edges1074) = true := Eq.refl true

private theorem adjRaw1074 : ((predecessorsFrom code1074 vertices1074 edges1074).toList == adj1074.toList) = true := Eq.refl true

private theorem adjChecked1074 : (letI := codeOrder code1074; indexedPredecessors code1074.graph) = adj1074 := by
  rw [← predecessorsFrom_eq, verticesChecked1074, beq_iff_eq.mp edgesChecked1074]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1074)

private theorem serial1074 : serialCode code1074 = [17, 289, 306, 562, 563] := Eq.refl [17, 289, 306, 562, 563]

private theorem decoded1074 : decodeKey 4 [17, 289, 306, 562, 563] = some code1074 := by
  rw [← serial1074]
  exact decodeKey_serial code1074 (by decide) (by decide +kernel)

private def code1075 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 0, 4].get⟩

private def adj1075 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 8, 12], [2, 7], [6, 8], [5, 7], [3, 10], [9, 11], [10, 12], [5, 11]]

private def witness1075 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1075 : Vector Nat 13 := #v[0, 22, 50, 56, 42, 42, 14, 14, 18, 20, 8, 6, 16]

private theorem bfs1075 : bfsCheck 13 (adjData adj1075) (witnessData witness1075) = true := Eq.refl true

private theorem scores1075 : scoresCheck 13 2 (witnessData witness1075) scaled1075.toList = true := Eq.refl true

private theorem margin1075 : marginCheck 13 (adjData adj1075) scaled1075.toList = true := Eq.refl true

private def vertices1075 : Vector code1075.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1075.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1075.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1075.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1075.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1075.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1075.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1075.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1075.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1075.extra 4))⟩]

private def edges1075 : List (code1075.Vertex × code1075.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1075.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1075.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1075.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1075.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1075.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1075.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1075.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1075.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1075.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1075.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1075.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1075.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1075.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1075.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1075.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1075.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1075.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1075.extra 4))⟩, Sum.inl 3)]

private theorem increasing1075 : MostafaCompact.increasing (vertices1075.toList.map (vertexKey code1075)) = true := Eq.refl true

private theorem verticesChecked1075 : (letI := codeOrder code1075; vertexVector code1075.Vertex) = vertices1075 :=
  vertexVector_of_increasing code1075 vertices1075 increasing1075

private theorem edgesChecked1075 : ((orderedEdges code1075) == edges1075) = true := Eq.refl true

private theorem adjRaw1075 : ((predecessorsFrom code1075 vertices1075 edges1075).toList == adj1075.toList) = true := Eq.refl true

private theorem adjChecked1075 : (letI := codeOrder code1075; indexedPredecessors code1075.graph) = adj1075 := by
  rw [← predecessorsFrom_eq, verticesChecked1075, beq_iff_eq.mp edgesChecked1075]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1075)

private theorem serial1075 : serialCode code1075 = [17, 289, 307, 560, 564] := Eq.refl [17, 289, 307, 560, 564]

private theorem decoded1075 : decodeKey 4 [17, 289, 307, 560, 564] = some code1075 := by
  rw [← serial1075]
  exact decodeKey_serial code1075 (by decide) (by decide +kernel)

private def code1076 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 1, 3].get⟩

private def adj1076 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 10], [2, 3], [8, 9, 12], [2, 7], [6, 8], [5, 7], [3, 5], [3, 11], [10, 12], [5, 11]]

private def witness1076 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (5, 3), (3, 2), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1076 : Vector Nat 13 := #v[0, 66, 158, 139, 116, 97, 65, 60, 64, 53, 48, 26, 32]

private theorem bfs1076 : bfsCheck 13 (adjData adj1076) (witnessData witness1076) = true := Eq.refl true

private theorem scores1076 : scoresCheck 13 6 (witnessData witness1076) scaled1076.toList = true := Eq.refl true

private theorem margin1076 : marginCheck 13 (adjData adj1076) scaled1076.toList = true := Eq.refl true

private def vertices1076 : Vector code1076.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1076.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1076.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1076.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1076.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1076.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1076.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1076.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1076.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1076.extra 4))⟩]

private def edges1076 : List (code1076.Vertex × code1076.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1076.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1076.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1076.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1076.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1076.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1076.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1076.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1076.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1076.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1076.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1076.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1076.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1076.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1076.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1076.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1076.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1076.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1076.extra 4))⟩, Sum.inl 3)]

private theorem increasing1076 : MostafaCompact.increasing (vertices1076.toList.map (vertexKey code1076)) = true := Eq.refl true

private theorem verticesChecked1076 : (letI := codeOrder code1076; vertexVector code1076.Vertex) = vertices1076 :=
  vertexVector_of_increasing code1076 vertices1076 increasing1076

private theorem edgesChecked1076 : ((orderedEdges code1076) == edges1076) = true := Eq.refl true

private theorem adjRaw1076 : ((predecessorsFrom code1076 vertices1076 edges1076).toList == adj1076.toList) = true := Eq.refl true

private theorem adjChecked1076 : (letI := codeOrder code1076; indexedPredecessors code1076.graph) = adj1076 := by
  rw [← predecessorsFrom_eq, verticesChecked1076, beq_iff_eq.mp edgesChecked1076]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1076)

private theorem serial1076 : serialCode code1076 = [17, 289, 307, 561, 563] := Eq.refl [17, 289, 307, 561, 563]

private theorem decoded1076 : decodeKey 4 [17, 289, 307, 561, 563] = some code1076 := by
  rw [← serial1076]
  exact decodeKey_serial code1076 (by decide) (by decide +kernel)

private def code1077 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 2, 2].get⟩

private def adj1077 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 11], [2, 3], [8, 10, 12], [2, 7], [6, 8], [5, 7], [3, 10], [5, 9], [3, 12], [5, 11]]

private def witness1077 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1077 : Vector Nat 13 := #v[0, 22, 54, 42, 38, 26, 24, 22, 22, 14, 10, 14, 10]

private theorem bfs1077 : bfsCheck 13 (adjData adj1077) (witnessData witness1077) = true := Eq.refl true

private theorem scores1077 : scoresCheck 13 2 (witnessData witness1077) scaled1077.toList = true := Eq.refl true

private theorem margin1077 : marginCheck 13 (adjData adj1077) scaled1077.toList = true := Eq.refl true

private def vertices1077 : Vector code1077.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1077.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1077.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1077.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1077.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1077.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1077.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1077.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1077.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1077.extra 4))⟩]

private def edges1077 : List (code1077.Vertex × code1077.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1077.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1077.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1077.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1077.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1077.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1077.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1077.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1077.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1077.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1077.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1077.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1077.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1077.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1077.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1077.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1077.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1077.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1077.extra 4))⟩, Sum.inl 3)]

private theorem increasing1077 : MostafaCompact.increasing (vertices1077.toList.map (vertexKey code1077)) = true := Eq.refl true

private theorem verticesChecked1077 : (letI := codeOrder code1077; vertexVector code1077.Vertex) = vertices1077 :=
  vertexVector_of_increasing code1077 vertices1077 increasing1077

private theorem edgesChecked1077 : ((orderedEdges code1077) == edges1077) = true := Eq.refl true

private theorem adjRaw1077 : ((predecessorsFrom code1077 vertices1077 edges1077).toList == adj1077.toList) = true := Eq.refl true

private theorem adjChecked1077 : (letI := codeOrder code1077; indexedPredecessors code1077.graph) = adj1077 := by
  rw [← predecessorsFrom_eq, verticesChecked1077, beq_iff_eq.mp edgesChecked1077]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1077)

private theorem serial1077 : serialCode code1077 = [17, 289, 307, 562, 562] := Eq.refl [17, 289, 307, 562, 562]

private theorem decoded1077 : decodeKey 4 [17, 289, 307, 562, 562] = some code1077 := by
  rw [← serial1077]
  exact decodeKey_serial code1077 (by decide) (by decide +kernel)

private def code1078 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 0, 3].get⟩

private def adj1078 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 10], [2, 3], [3, 9, 12], [2, 7], [6, 8], [7, 9], [5, 8], [3, 11], [10, 12], [5, 11]]

private def witness1078 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1078 : Vector Nat 13 := #v[0, 22, 55, 52, 43, 40, 20, 16, 17, 21, 12, 2, 8]

private theorem bfs1078 : bfsCheck 13 (adjData adj1078) (witnessData witness1078) = true := Eq.refl true

private theorem scores1078 : scoresCheck 13 2 (witnessData witness1078) scaled1078.toList = true := Eq.refl true

private theorem margin1078 : marginCheck 13 (adjData adj1078) scaled1078.toList = true := Eq.refl true

private def vertices1078 : Vector code1078.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1078.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1078.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1078.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1078.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1078.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1078.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1078.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1078.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1078.extra 4))⟩]

private def edges1078 : List (code1078.Vertex × code1078.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1078.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1078.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1078.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1078.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1078.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1078.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1078.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1078.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1078.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1078.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1078.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1078.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1078.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1078.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1078.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1078.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1078.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1078.extra 4))⟩, Sum.inl 3)]

private theorem increasing1078 : MostafaCompact.increasing (vertices1078.toList.map (vertexKey code1078)) = true := Eq.refl true

private theorem verticesChecked1078 : (letI := codeOrder code1078; vertexVector code1078.Vertex) = vertices1078 :=
  vertexVector_of_increasing code1078 vertices1078 increasing1078

private theorem edgesChecked1078 : ((orderedEdges code1078) == edges1078) = true := Eq.refl true

private theorem adjRaw1078 : ((predecessorsFrom code1078 vertices1078 edges1078).toList == adj1078.toList) = true := Eq.refl true

private theorem adjChecked1078 : (letI := codeOrder code1078; indexedPredecessors code1078.graph) = adj1078 := by
  rw [← predecessorsFrom_eq, verticesChecked1078, beq_iff_eq.mp edgesChecked1078]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1078)

private theorem serial1078 : serialCode code1078 = [17, 289, 308, 560, 563] := Eq.refl [17, 289, 308, 560, 563]

private theorem decoded1078 : decodeKey 4 [17, 289, 308, 560, 563] = some code1078 := by
  rw [← serial1078]
  exact decodeKey_serial code1078 (by decide) (by decide +kernel)

private def code1079 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 1, 2].get⟩

private def adj1079 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 11], [2, 3], [9, 10, 12], [2, 7], [6, 8], [7, 9], [5, 8], [3, 5], [3, 12], [5, 11]]

private def witness1079 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1079 : Vector Nat 13 := #v[0, 22, 56, 42, 40, 26, 25, 21, 20, 20, 16, 11, 7]

private theorem bfs1079 : bfsCheck 13 (adjData adj1079) (witnessData witness1079) = true := Eq.refl true

private theorem scores1079 : scoresCheck 13 2 (witnessData witness1079) scaled1079.toList = true := Eq.refl true

private theorem margin1079 : marginCheck 13 (adjData adj1079) scaled1079.toList = true := Eq.refl true

private def vertices1079 : Vector code1079.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1079.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1079.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1079.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1079.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1079.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1079.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1079.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1079.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1079.extra 4))⟩]

private def edges1079 : List (code1079.Vertex × code1079.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1079.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1079.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1079.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1079.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1079.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1079.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1079.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1079.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1079.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1079.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1079.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1079.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1079.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1079.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1079.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1079.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1079.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1079.extra 4))⟩, Sum.inl 3)]

private theorem increasing1079 : MostafaCompact.increasing (vertices1079.toList.map (vertexKey code1079)) = true := Eq.refl true

private theorem verticesChecked1079 : (letI := codeOrder code1079; vertexVector code1079.Vertex) = vertices1079 :=
  vertexVector_of_increasing code1079 vertices1079 increasing1079

private theorem edgesChecked1079 : ((orderedEdges code1079) == edges1079) = true := Eq.refl true

private theorem adjRaw1079 : ((predecessorsFrom code1079 vertices1079 edges1079).toList == adj1079.toList) = true := Eq.refl true

private theorem adjChecked1079 : (letI := codeOrder code1079; indexedPredecessors code1079.graph) = adj1079 := by
  rw [← predecessorsFrom_eq, verticesChecked1079, beq_iff_eq.mp edgesChecked1079]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1079)

private theorem serial1079 : serialCode code1079 = [17, 289, 308, 561, 562] := Eq.refl [17, 289, 308, 561, 562]

private theorem decoded1079 : decodeKey 4 [17, 289, 308, 561, 562] = some code1079 := by
  rw [← serial1079]
  exact decodeKey_serial code1079 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1068).take 12 = [[17, 289, 305, 560, 566], [17, 289, 305, 561, 565], [17, 289, 305, 562, 564], [17, 289, 305, 563, 563], [17, 289, 306, 560, 565], [17, 289, 306, 561, 564], [17, 289, 306, 562, 563], [17, 289, 307, 560, 564], [17, 289, 307, 561, 563], [17, 289, 307, 562, 562], [17, 289, 308, 560, 563], [17, 289, 308, 561, 562]] :=
  Eq.refl [[17, 289, 305, 560, 566], [17, 289, 305, 561, 565], [17, 289, 305, 562, 564], [17, 289, 305, 563, 563], [17, 289, 306, 560, 565], [17, 289, 306, 561, 564], [17, 289, 306, 562, 563], [17, 289, 307, 560, 564], [17, 289, 307, 561, 563], [17, 289, 307, 562, 562], [17, 289, 308, 560, 563], [17, 289, 308, 561, 562]]

theorem slice1068 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1068 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1068 (MostafaFinal.strict_of_compact code1068 adj1068 witness1068
    scaled1068 2 adjChecked1068.symm bfs1068 scores1068 margin1068)
  (scoresOn_cons decoded1069 (MostafaFinal.strict_of_compact code1069 adj1069 witness1069
    scaled1069 6 adjChecked1069.symm bfs1069 scores1069 margin1069)
  (scoresOn_cons decoded1070 (MostafaFinal.strict_of_compact code1070 adj1070 witness1070
    scaled1070 2 adjChecked1070.symm bfs1070 scores1070 margin1070)
  (scoresOn_cons decoded1071 (MostafaFinal.strict_of_compact code1071 adj1071 witness1071
    scaled1071 6 adjChecked1071.symm bfs1071 scores1071 margin1071)
  (scoresOn_cons decoded1072 (MostafaFinal.strict_of_compact code1072 adj1072 witness1072
    scaled1072 2 adjChecked1072.symm bfs1072 scores1072 margin1072)
  (scoresOn_cons decoded1073 (MostafaFinal.strict_of_compact code1073 adj1073 witness1073
    scaled1073 2 adjChecked1073.symm bfs1073 scores1073 margin1073)
  (scoresOn_cons decoded1074 (MostafaFinal.strict_of_compact code1074 adj1074 witness1074
    scaled1074 2 adjChecked1074.symm bfs1074 scores1074 margin1074)
  (scoresOn_cons decoded1075 (MostafaFinal.strict_of_compact code1075 adj1075 witness1075
    scaled1075 2 adjChecked1075.symm bfs1075 scores1075 margin1075)
  (scoresOn_cons decoded1076 (MostafaFinal.strict_of_compact code1076 adj1076 witness1076
    scaled1076 6 adjChecked1076.symm bfs1076 scores1076 margin1076)
  (scoresOn_cons decoded1077 (MostafaFinal.strict_of_compact code1077 adj1077 witness1077
    scaled1077 2 adjChecked1077.symm bfs1077 scores1077 margin1077)
  (scoresOn_cons decoded1078 (MostafaFinal.strict_of_compact code1078 adj1078 witness1078
    scaled1078 2 adjChecked1078.symm bfs1078 scores1078 margin1078)
  (scoresOn_cons decoded1079 (MostafaFinal.strict_of_compact code1079 adj1079 witness1079
    scaled1079 2 adjChecked1079.symm bfs1079 scores1079 margin1079)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1068N12Extra
