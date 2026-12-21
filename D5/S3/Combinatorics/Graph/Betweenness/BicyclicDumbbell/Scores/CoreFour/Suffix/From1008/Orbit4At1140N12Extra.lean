/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1140N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1140 through 1151. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1140N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1140 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 2, 0, 3].get⟩

private def adj1140 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 10], [2, 4], [4, 9, 12], [2, 3], [2, 9], [6, 8], [4, 11], [10, 12], [6, 11]]

private def witness1140 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1140 : Vector Nat 13 := #v[0, 22, 69, 40, 45, 42, 29, 54, 21, 18, 14, 2, 6]

private theorem bfs1140 : bfsCheck 13 (adjData adj1140) (witnessData witness1140) = true := Eq.refl true

private theorem scores1140 : scoresCheck 13 2 (witnessData witness1140) scaled1140.toList = true := Eq.refl true

private theorem margin1140 : marginCheck 13 (adjData adj1140) scaled1140.toList = true := Eq.refl true

private def vertices1140 : Vector code1140.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1140.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1140.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1140.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1140.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1140.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1140.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1140.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1140.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1140.extra 4))⟩]

private def edges1140 : List (code1140.Vertex × code1140.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1140.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1140.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1140.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1140.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1140.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1140.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1140.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1140.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1140.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1140.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1140.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1140.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1140.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1140.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1140.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1140.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1140.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1140.extra 4))⟩, Sum.inl 3)]

private theorem increasing1140 : MostafaCompact.increasing (vertices1140.toList.map (vertexKey code1140)) = true := Eq.refl true

private theorem verticesChecked1140 : (letI := codeOrder code1140; vertexVector code1140.Vertex) = vertices1140 :=
  vertexVector_of_increasing code1140 vertices1140 increasing1140

private theorem edgesChecked1140 : ((orderedEdges code1140) == edges1140) = true := Eq.refl true

private theorem adjRaw1140 : ((predecessorsFrom code1140 vertices1140 edges1140).toList == adj1140.toList) = true := Eq.refl true

private theorem adjChecked1140 : (letI := codeOrder code1140; indexedPredecessors code1140.graph) = adj1140 := by
  rw [← predecessorsFrom_eq, verticesChecked1140, beq_iff_eq.mp edgesChecked1140]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1140)

private theorem serial1140 : serialCode code1140 = [19, 289, 306, 560, 563] := Eq.refl [19, 289, 306, 560, 563]

private theorem decoded1140 : decodeKey 4 [19, 289, 306, 560, 563] = some code1140 := by
  rw [← serial1140]
  exact decodeKey_serial code1140 (by decide) (by decide +kernel)

private def code1141 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 2, 1, 2].get⟩

private def adj1141 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 10, 11], [2, 4], [9, 10, 12], [2, 3], [2, 9], [6, 8], [4, 6], [4, 12], [6, 11]]

private def witness1141 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1141 : Vector Nat 13 := #v[0, 22, 71, 40, 36, 38, 20, 54, 27, 22, 6, 9, 5]

private theorem bfs1141 : bfsCheck 13 (adjData adj1141) (witnessData witness1141) = true := Eq.refl true

private theorem scores1141 : scoresCheck 13 2 (witnessData witness1141) scaled1141.toList = true := Eq.refl true

private theorem margin1141 : marginCheck 13 (adjData adj1141) scaled1141.toList = true := Eq.refl true

private def vertices1141 : Vector code1141.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1141.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1141.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1141.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1141.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1141.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1141.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1141.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1141.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1141.extra 4))⟩]

private def edges1141 : List (code1141.Vertex × code1141.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1141.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1141.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1141.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1141.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1141.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1141.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1141.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1141.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1141.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1141.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1141.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1141.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1141.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1141.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1141.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1141.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1141.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1141.extra 4))⟩, Sum.inl 3)]

private theorem increasing1141 : MostafaCompact.increasing (vertices1141.toList.map (vertexKey code1141)) = true := Eq.refl true

private theorem verticesChecked1141 : (letI := codeOrder code1141; vertexVector code1141.Vertex) = vertices1141 :=
  vertexVector_of_increasing code1141 vertices1141 increasing1141

private theorem edgesChecked1141 : ((orderedEdges code1141) == edges1141) = true := Eq.refl true

private theorem adjRaw1141 : ((predecessorsFrom code1141 vertices1141 edges1141).toList == adj1141.toList) = true := Eq.refl true

private theorem adjChecked1141 : (letI := codeOrder code1141; indexedPredecessors code1141.graph) = adj1141 := by
  rw [← predecessorsFrom_eq, verticesChecked1141, beq_iff_eq.mp edgesChecked1141]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1141)

private theorem serial1141 : serialCode code1141 = [19, 289, 306, 561, 562] := Eq.refl [19, 289, 306, 561, 562]

private theorem decoded1141 : decodeKey 4 [19, 289, 306, 561, 562] = some code1141 := by
  rw [← serial1141]
  exact decodeKey_serial code1141 (by decide) (by decide +kernel)

private def code1142 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 3, 0, 2].get⟩

private def adj1142 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 11], [2, 4], [4, 10, 12], [2, 3], [2, 9], [8, 10], [6, 9], [4, 12], [6, 11]]

private def witness1142 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 2), (4, 1), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (3, 2), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1142 : Vector Nat 13 := #v[0, 22, 72, 40, 43, 44, 23, 54, 22, 16, 12, 7, 3]

private theorem bfs1142 : bfsCheck 13 (adjData adj1142) (witnessData witness1142) = true := Eq.refl true

private theorem scores1142 : scoresCheck 13 2 (witnessData witness1142) scaled1142.toList = true := Eq.refl true

private theorem margin1142 : marginCheck 13 (adjData adj1142) scaled1142.toList = true := Eq.refl true

private def vertices1142 : Vector code1142.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1142.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1142.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1142.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1142.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1142.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1142.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1142.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1142.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1142.extra 4))⟩]

private def edges1142 : List (code1142.Vertex × code1142.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1142.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1142.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1142.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1142.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1142.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1142.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1142.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1142.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1142.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1142.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1142.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1142.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1142.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1142.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1142.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1142.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1142.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1142.extra 4))⟩, Sum.inl 3)]

private theorem increasing1142 : MostafaCompact.increasing (vertices1142.toList.map (vertexKey code1142)) = true := Eq.refl true

private theorem verticesChecked1142 : (letI := codeOrder code1142; vertexVector code1142.Vertex) = vertices1142 :=
  vertexVector_of_increasing code1142 vertices1142 increasing1142

private theorem edgesChecked1142 : ((orderedEdges code1142) == edges1142) = true := Eq.refl true

private theorem adjRaw1142 : ((predecessorsFrom code1142 vertices1142 edges1142).toList == adj1142.toList) = true := Eq.refl true

private theorem adjChecked1142 : (letI := codeOrder code1142; indexedPredecessors code1142.graph) = adj1142 := by
  rw [← predecessorsFrom_eq, verticesChecked1142, beq_iff_eq.mp edgesChecked1142]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1142)

private theorem serial1142 : serialCode code1142 = [19, 289, 307, 560, 562] := Eq.refl [19, 289, 307, 560, 562]

private theorem decoded1142 : decodeKey 4 [19, 289, 307, 560, 562] = some code1142 := by
  rw [← serial1142]
  exact decodeKey_serial code1142 (by decide) (by decide +kernel)

private def code1143 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 3, 1, 1].get⟩

private def adj1143 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 11, 12], [2, 4], [10, 11, 12], [2, 3], [2, 9], [8, 10], [6, 9], [4, 6], [4, 6]]

private def witness1143 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (8, 3), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (7, 3), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 3), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (6, 3), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(8, 3), (7, 3), (4, 3), (6, 3), (2, 2), (3, 2), (0, 1), (5, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (5, 3), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 3), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (4, 3), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1143 : Vector Nat 13 := #v[0, 66, 220, 120, 111, 124, 47, 162, 80, 60, 44, 23, 23]

private theorem bfs1143 : bfsCheck 13 (adjData adj1143) (witnessData witness1143) = true := Eq.refl true

private theorem scores1143 : scoresCheck 13 6 (witnessData witness1143) scaled1143.toList = true := Eq.refl true

private theorem margin1143 : marginCheck 13 (adjData adj1143) scaled1143.toList = true := Eq.refl true

private def vertices1143 : Vector code1143.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1143.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1143.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1143.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1143.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1143.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1143.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1143.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1143.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1143.extra 4))⟩]

private def edges1143 : List (code1143.Vertex × code1143.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1143.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1143.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1143.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1143.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1143.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1143.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1143.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1143.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1143.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1143.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1143.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1143.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1143.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1143.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1143.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1143.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1143.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1143.extra 4))⟩, Sum.inl 3)]

private theorem increasing1143 : MostafaCompact.increasing (vertices1143.toList.map (vertexKey code1143)) = true := Eq.refl true

private theorem verticesChecked1143 : (letI := codeOrder code1143; vertexVector code1143.Vertex) = vertices1143 :=
  vertexVector_of_increasing code1143 vertices1143 increasing1143

private theorem edgesChecked1143 : ((orderedEdges code1143) == edges1143) = true := Eq.refl true

private theorem adjRaw1143 : ((predecessorsFrom code1143 vertices1143 edges1143).toList == adj1143.toList) = true := Eq.refl true

private theorem adjChecked1143 : (letI := codeOrder code1143; indexedPredecessors code1143.graph) = adj1143 := by
  rw [← predecessorsFrom_eq, verticesChecked1143, beq_iff_eq.mp edgesChecked1143]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1143)

private theorem serial1143 : serialCode code1143 = [19, 289, 307, 561, 561] := Eq.refl [19, 289, 307, 561, 561]

private theorem decoded1143 : decodeKey 4 [19, 289, 307, 561, 561] = some code1143 := by
  rw [← serial1143]
  exact decodeKey_serial code1143 (by decide) (by decide +kernel)

private def code1144 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 2, 0, 2].get⟩

private def adj1144 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [6, 7, 11], [2, 7], [4, 10, 12], [4, 5], [2, 3], [2, 10], [6, 9], [4, 12], [6, 11]]

private def witness1144 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (7, 1), (6, 1), (3, 1), (5, 1), (6, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (6, 1), (5, 1), (2, 1), (4, 1), (5, 1), (7, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 2), (4, 2), (1, 1), (3, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1144 : Vector Nat 13 := #v[0, 22, 70, 40, 27, 32, 27, 28, 54, 32, 28, 3, 3]

private theorem bfs1144 : bfsCheck 13 (adjData adj1144) (witnessData witness1144) = true := Eq.refl true

private theorem scores1144 : scoresCheck 13 2 (witnessData witness1144) scaled1144.toList = true := Eq.refl true

private theorem margin1144 : marginCheck 13 (adjData adj1144) scaled1144.toList = true := Eq.refl true

private def vertices1144 : Vector code1144.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1144.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1144.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1144.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1144.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1144.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1144.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1144.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1144.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1144.extra 4))⟩]

private def edges1144 : List (code1144.Vertex × code1144.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1144.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1144.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1144.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1144.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1144.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1144.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1144.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1144.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1144.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1144.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1144.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1144.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1144.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1144.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1144.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1144.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1144.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1144.extra 4))⟩, Sum.inl 3)]

private theorem increasing1144 : MostafaCompact.increasing (vertices1144.toList.map (vertexKey code1144)) = true := Eq.refl true

private theorem verticesChecked1144 : (letI := codeOrder code1144; vertexVector code1144.Vertex) = vertices1144 :=
  vertexVector_of_increasing code1144 vertices1144 increasing1144

private theorem edgesChecked1144 : ((orderedEdges code1144) == edges1144) = true := Eq.refl true

private theorem adjRaw1144 : ((predecessorsFrom code1144 vertices1144 edges1144).toList == adj1144.toList) = true := Eq.refl true

private theorem adjChecked1144 : (letI := codeOrder code1144; indexedPredecessors code1144.graph) = adj1144 := by
  rw [← predecessorsFrom_eq, verticesChecked1144, beq_iff_eq.mp edgesChecked1144]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1144)

private theorem serial1144 : serialCode code1144 = [19, 290, 306, 560, 562] := Eq.refl [19, 290, 306, 560, 562]

private theorem decoded1144 : decodeKey 4 [19, 290, 306, 560, 562] = some code1144 := by
  rw [← serial1144]
  exact decodeKey_serial code1144 (by decide) (by decide +kernel)

private def code1145 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 2, 1, 1].get⟩

private def adj1145 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [7, 11, 12], [2, 7], [10, 11, 12], [4, 5], [2, 3], [2, 10], [6, 9], [4, 6], [4, 6]]

private def witness1145 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (7, 1), (6, 1), (3, 1), (5, 1), (6, 1), (8, 2), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (6, 1), (5, 1), (2, 1), (4, 1), (5, 1), (7, 2), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (6, 2), (6, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (4, 3), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 2), (4, 3), (0, 1), (3, 2), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 3), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (1, 1), (4, 3), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1145 : Vector Nat 13 := #v[0, 66, 216, 120, 71, 100, 71, 84, 162, 100, 84, 15, 15]

private theorem bfs1145 : bfsCheck 13 (adjData adj1145) (witnessData witness1145) = true := Eq.refl true

private theorem scores1145 : scoresCheck 13 6 (witnessData witness1145) scaled1145.toList = true := Eq.refl true

private theorem margin1145 : marginCheck 13 (adjData adj1145) scaled1145.toList = true := Eq.refl true

private def vertices1145 : Vector code1145.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1145.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1145.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1145.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1145.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1145.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1145.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1145.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1145.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1145.extra 4))⟩]

private def edges1145 : List (code1145.Vertex × code1145.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1145.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1145.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1145.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1145.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1145.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1145.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1145.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1145.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1145.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1145.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1145.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1145.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1145.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1145.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1145.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1145.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1145.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1145.extra 4))⟩, Sum.inl 3)]

private theorem increasing1145 : MostafaCompact.increasing (vertices1145.toList.map (vertexKey code1145)) = true := Eq.refl true

private theorem verticesChecked1145 : (letI := codeOrder code1145; vertexVector code1145.Vertex) = vertices1145 :=
  vertexVector_of_increasing code1145 vertices1145 increasing1145

private theorem edgesChecked1145 : ((orderedEdges code1145) == edges1145) = true := Eq.refl true

private theorem adjRaw1145 : ((predecessorsFrom code1145 vertices1145 edges1145).toList == adj1145.toList) = true := Eq.refl true

private theorem adjChecked1145 : (letI := codeOrder code1145; indexedPredecessors code1145.graph) = adj1145 := by
  rw [← predecessorsFrom_eq, verticesChecked1145, beq_iff_eq.mp edgesChecked1145]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1145)

private theorem serial1145 : serialCode code1145 = [19, 290, 306, 561, 561] := Eq.refl [19, 290, 306, 561, 561]

private theorem decoded1145 : decodeKey 4 [19, 290, 306, 561, 561] = some code1145 := by
  rw [← serial1145]
  exact decodeKey_serial code1145 (by decide) (by decide +kernel)

private def code1146 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 0, 5].get⟩

private def adj1146 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 5, 8], [2, 4, 12], [3, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1146 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 1), (3, 1), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1146 : Vector Nat 13 := #v[0, 22, 70, 40, 36, 36, 54, 64, 24, 12, 6, 12, 24]

private theorem bfs1146 : bfsCheck 13 (adjData adj1146) (witnessData witness1146) = true := Eq.refl true

private theorem scores1146 : scoresCheck 13 2 (witnessData witness1146) scaled1146.toList = true := Eq.refl true

private theorem margin1146 : marginCheck 13 (adjData adj1146) scaled1146.toList = true := Eq.refl true

private def vertices1146 : Vector code1146.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1146.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1146.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1146.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1146.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1146.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1146.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1146.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1146.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1146.extra 4))⟩]

private def edges1146 : List (code1146.Vertex × code1146.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1146.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1146.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1146.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1146.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1146.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1146.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1146.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1146.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1146.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1146.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1146.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1146.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1146.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1146.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1146.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1146.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1146.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1146.extra 4))⟩, Sum.inl 3)]

private theorem increasing1146 : MostafaCompact.increasing (vertices1146.toList.map (vertexKey code1146)) = true := Eq.refl true

private theorem verticesChecked1146 : (letI := codeOrder code1146; vertexVector code1146.Vertex) = vertices1146 :=
  vertexVector_of_increasing code1146 vertices1146 increasing1146

private theorem edgesChecked1146 : ((orderedEdges code1146) == edges1146) = true := Eq.refl true

private theorem adjRaw1146 : ((predecessorsFrom code1146 vertices1146 edges1146).toList == adj1146.toList) = true := Eq.refl true

private theorem adjChecked1146 : (letI := codeOrder code1146; indexedPredecessors code1146.graph) = adj1146 := by
  rw [← predecessorsFrom_eq, verticesChecked1146, beq_iff_eq.mp edgesChecked1146]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1146)

private theorem serial1146 : serialCode code1146 = [20, 288, 304, 560, 565] := Eq.refl [20, 288, 304, 560, 565]

private theorem decoded1146 : decodeKey 4 [20, 288, 304, 560, 565] = some code1146 := by
  rw [← serial1146]
  exact decodeKey_serial code1146 (by decide) (by decide +kernel)

private def code1147 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 1, 4].get⟩

private def adj1147 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 9], [2, 8, 12], [3, 7], [2, 6], [4, 5], [4, 10], [9, 11], [10, 12], [5, 11]]

private def witness1147 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (1, 1), (4, 2), (3, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1147 : Vector Nat 13 := #v[0, 22, 73, 40, 36, 36, 54, 64, 3, 18, 6, 6, 18]

private theorem bfs1147 : bfsCheck 13 (adjData adj1147) (witnessData witness1147) = true := Eq.refl true

private theorem scores1147 : scoresCheck 13 2 (witnessData witness1147) scaled1147.toList = true := Eq.refl true

private theorem margin1147 : marginCheck 13 (adjData adj1147) scaled1147.toList = true := Eq.refl true

private def vertices1147 : Vector code1147.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1147.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1147.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1147.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1147.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1147.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1147.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1147.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1147.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1147.extra 4))⟩]

private def edges1147 : List (code1147.Vertex × code1147.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1147.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1147.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1147.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1147.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1147.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1147.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1147.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1147.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1147.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1147.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1147.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1147.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1147.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1147.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1147.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1147.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1147.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1147.extra 4))⟩, Sum.inl 3)]

private theorem increasing1147 : MostafaCompact.increasing (vertices1147.toList.map (vertexKey code1147)) = true := Eq.refl true

private theorem verticesChecked1147 : (letI := codeOrder code1147; vertexVector code1147.Vertex) = vertices1147 :=
  vertexVector_of_increasing code1147 vertices1147 increasing1147

private theorem edgesChecked1147 : ((orderedEdges code1147) == edges1147) = true := Eq.refl true

private theorem adjRaw1147 : ((predecessorsFrom code1147 vertices1147 edges1147).toList == adj1147.toList) = true := Eq.refl true

private theorem adjChecked1147 : (letI := codeOrder code1147; indexedPredecessors code1147.graph) = adj1147 := by
  rw [← predecessorsFrom_eq, verticesChecked1147, beq_iff_eq.mp edgesChecked1147]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1147)

private theorem serial1147 : serialCode code1147 = [20, 288, 304, 561, 564] := Eq.refl [20, 288, 304, 561, 564]

private theorem decoded1147 : decodeKey 4 [20, 288, 304, 561, 564] = some code1147 := by
  rw [← serial1147]
  exact decodeKey_serial code1147 (by decide) (by decide +kernel)

private def code1148 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 2, 3].get⟩

private def adj1148 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 10], [2, 9, 12], [3, 7], [2, 6], [4, 9], [5, 8], [4, 11], [10, 12], [5, 11]]

private def witness1148 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (7, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 2), (4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (2, 1), (5, 2), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1148 : Vector Nat 13 := #v[0, 22, 74, 40, 37, 37, 54, 64, 4, 4, 11, 4, 11]

private theorem bfs1148 : bfsCheck 13 (adjData adj1148) (witnessData witness1148) = true := Eq.refl true

private theorem scores1148 : scoresCheck 13 2 (witnessData witness1148) scaled1148.toList = true := Eq.refl true

private theorem margin1148 : marginCheck 13 (adjData adj1148) scaled1148.toList = true := Eq.refl true

private def vertices1148 : Vector code1148.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1148.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1148.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1148.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1148.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1148.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1148.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1148.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1148.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1148.extra 4))⟩]

private def edges1148 : List (code1148.Vertex × code1148.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1148.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1148.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1148.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1148.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1148.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1148.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1148.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1148.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1148.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1148.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1148.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1148.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1148.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1148.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1148.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1148.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1148.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1148.extra 4))⟩, Sum.inl 3)]

private theorem increasing1148 : MostafaCompact.increasing (vertices1148.toList.map (vertexKey code1148)) = true := Eq.refl true

private theorem verticesChecked1148 : (letI := codeOrder code1148; vertexVector code1148.Vertex) = vertices1148 :=
  vertexVector_of_increasing code1148 vertices1148 increasing1148

private theorem edgesChecked1148 : ((orderedEdges code1148) == edges1148) = true := Eq.refl true

private theorem adjRaw1148 : ((predecessorsFrom code1148 vertices1148 edges1148).toList == adj1148.toList) = true := Eq.refl true

private theorem adjChecked1148 : (letI := codeOrder code1148; indexedPredecessors code1148.graph) = adj1148 := by
  rw [← predecessorsFrom_eq, verticesChecked1148, beq_iff_eq.mp edgesChecked1148]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1148)

private theorem serial1148 : serialCode code1148 = [20, 288, 304, 562, 563] := Eq.refl [20, 288, 304, 562, 563]

private theorem decoded1148 : decodeKey 4 [20, 288, 304, 562, 563] = some code1148 := by
  rw [← serial1148]
  exact decodeKey_serial code1148 (by decide) (by decide +kernel)

private def code1149 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 0, 4].get⟩

private def adj1149 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 5, 9], [4, 7, 12], [3, 8], [2, 5], [2, 6], [4, 10], [9, 11], [10, 12], [5, 11]]

private def witness1149 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (3, 1), (6, 1), (4, 1), (7, 1), (8, 1), (9, 3), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (2, 1), (5, 1), (3, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (4, 2), (1, 1), (3, 2), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (4, 3), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 2), (5, 1), (4, 3), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 3), (8, 3), (4, 3), (7, 3), (3, 2), (2, 1), (6, 3), (3, 1), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1149 : Vector Nat 13 := #v[0, 66, 218, 120, 154, 94, 162, 48, 192, 64, 24, 14, 44]

private theorem bfs1149 : bfsCheck 13 (adjData adj1149) (witnessData witness1149) = true := Eq.refl true

private theorem scores1149 : scoresCheck 13 6 (witnessData witness1149) scaled1149.toList = true := Eq.refl true

private theorem margin1149 : marginCheck 13 (adjData adj1149) scaled1149.toList = true := Eq.refl true

private def vertices1149 : Vector code1149.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1149.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1149.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1149.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1149.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1149.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1149.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1149.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1149.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1149.extra 4))⟩]

private def edges1149 : List (code1149.Vertex × code1149.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1149.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1149.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1149.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1149.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1149.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1149.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1149.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1149.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1149.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1149.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1149.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1149.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1149.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1149.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1149.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1149.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1149.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1149.extra 4))⟩, Sum.inl 3)]

private theorem increasing1149 : MostafaCompact.increasing (vertices1149.toList.map (vertexKey code1149)) = true := Eq.refl true

private theorem verticesChecked1149 : (letI := codeOrder code1149; vertexVector code1149.Vertex) = vertices1149 :=
  vertexVector_of_increasing code1149 vertices1149 increasing1149

private theorem edgesChecked1149 : ((orderedEdges code1149) == edges1149) = true := Eq.refl true

private theorem adjRaw1149 : ((predecessorsFrom code1149 vertices1149 edges1149).toList == adj1149.toList) = true := Eq.refl true

private theorem adjChecked1149 : (letI := codeOrder code1149; indexedPredecessors code1149.graph) = adj1149 := by
  rw [← predecessorsFrom_eq, verticesChecked1149, beq_iff_eq.mp edgesChecked1149]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1149)

private theorem serial1149 : serialCode code1149 = [20, 288, 305, 560, 564] := Eq.refl [20, 288, 305, 560, 564]

private theorem decoded1149 : decodeKey 4 [20, 288, 305, 560, 564] = some code1149 := by
  rw [← serial1149]
  exact decodeKey_serial code1149 (by decide) (by decide +kernel)

private def code1150 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 1, 3].get⟩

private def adj1150 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 9, 10], [7, 9, 12], [3, 8], [2, 5], [2, 6], [4, 5], [4, 11], [10, 12], [5, 11]]

private def witness1150 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (7, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 2), (4, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 2), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1150 : Vector Nat 13 := #v[0, 22, 74, 40, 42, 22, 54, 24, 64, 4, 16, 4, 6]

private theorem bfs1150 : bfsCheck 13 (adjData adj1150) (witnessData witness1150) = true := Eq.refl true

private theorem scores1150 : scoresCheck 13 2 (witnessData witness1150) scaled1150.toList = true := Eq.refl true

private theorem margin1150 : marginCheck 13 (adjData adj1150) scaled1150.toList = true := Eq.refl true

private def vertices1150 : Vector code1150.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1150.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1150.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1150.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1150.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1150.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1150.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1150.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1150.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1150.extra 4))⟩]

private def edges1150 : List (code1150.Vertex × code1150.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1150.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1150.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1150.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1150.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1150.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1150.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1150.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1150.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1150.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1150.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1150.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1150.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1150.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1150.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1150.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1150.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1150.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1150.extra 4))⟩, Sum.inl 3)]

private theorem increasing1150 : MostafaCompact.increasing (vertices1150.toList.map (vertexKey code1150)) = true := Eq.refl true

private theorem verticesChecked1150 : (letI := codeOrder code1150; vertexVector code1150.Vertex) = vertices1150 :=
  vertexVector_of_increasing code1150 vertices1150 increasing1150

private theorem edgesChecked1150 : ((orderedEdges code1150) == edges1150) = true := Eq.refl true

private theorem adjRaw1150 : ((predecessorsFrom code1150 vertices1150 edges1150).toList == adj1150.toList) = true := Eq.refl true

private theorem adjChecked1150 : (letI := codeOrder code1150; indexedPredecessors code1150.graph) = adj1150 := by
  rw [← predecessorsFrom_eq, verticesChecked1150, beq_iff_eq.mp edgesChecked1150]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1150)

private theorem serial1150 : serialCode code1150 = [20, 288, 305, 561, 563] := Eq.refl [20, 288, 305, 561, 563]

private theorem decoded1150 : decodeKey 4 [20, 288, 305, 561, 563] = some code1150 := by
  rw [← serial1150]
  exact decodeKey_serial code1150 (by decide) (by decide +kernel)

private def code1151 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 2, 2].get⟩

private def adj1151 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 9, 11], [7, 10, 12], [3, 8], [2, 5], [2, 6], [4, 10], [5, 9], [4, 12], [5, 11]]

private def witness1151 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (7, 1), (8, 2), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 3), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 3), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1151 : Vector Nat 13 := #v[0, 66, 224, 120, 126, 66, 162, 74, 192, 29, 14, 29, 14]

private theorem bfs1151 : bfsCheck 13 (adjData adj1151) (witnessData witness1151) = true := Eq.refl true

private theorem scores1151 : scoresCheck 13 6 (witnessData witness1151) scaled1151.toList = true := Eq.refl true

private theorem margin1151 : marginCheck 13 (adjData adj1151) scaled1151.toList = true := Eq.refl true

private def vertices1151 : Vector code1151.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1151.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1151.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1151.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1151.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1151.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1151.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1151.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1151.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1151.extra 4))⟩]

private def edges1151 : List (code1151.Vertex × code1151.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1151.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1151.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1151.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1151.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1151.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1151.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1151.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1151.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1151.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1151.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1151.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1151.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1151.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1151.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1151.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1151.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1151.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1151.extra 4))⟩, Sum.inl 3)]

private theorem increasing1151 : MostafaCompact.increasing (vertices1151.toList.map (vertexKey code1151)) = true := Eq.refl true

private theorem verticesChecked1151 : (letI := codeOrder code1151; vertexVector code1151.Vertex) = vertices1151 :=
  vertexVector_of_increasing code1151 vertices1151 increasing1151

private theorem edgesChecked1151 : ((orderedEdges code1151) == edges1151) = true := Eq.refl true

private theorem adjRaw1151 : ((predecessorsFrom code1151 vertices1151 edges1151).toList == adj1151.toList) = true := Eq.refl true

private theorem adjChecked1151 : (letI := codeOrder code1151; indexedPredecessors code1151.graph) = adj1151 := by
  rw [← predecessorsFrom_eq, verticesChecked1151, beq_iff_eq.mp edgesChecked1151]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1151)

private theorem serial1151 : serialCode code1151 = [20, 288, 305, 562, 562] := Eq.refl [20, 288, 305, 562, 562]

private theorem decoded1151 : decodeKey 4 [20, 288, 305, 562, 562] = some code1151 := by
  rw [← serial1151]
  exact decodeKey_serial code1151 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1140).take 12 = [[19, 289, 306, 560, 563], [19, 289, 306, 561, 562], [19, 289, 307, 560, 562], [19, 289, 307, 561, 561], [19, 290, 306, 560, 562], [19, 290, 306, 561, 561], [20, 288, 304, 560, 565], [20, 288, 304, 561, 564], [20, 288, 304, 562, 563], [20, 288, 305, 560, 564], [20, 288, 305, 561, 563], [20, 288, 305, 562, 562]] :=
  Eq.refl [[19, 289, 306, 560, 563], [19, 289, 306, 561, 562], [19, 289, 307, 560, 562], [19, 289, 307, 561, 561], [19, 290, 306, 560, 562], [19, 290, 306, 561, 561], [20, 288, 304, 560, 565], [20, 288, 304, 561, 564], [20, 288, 304, 562, 563], [20, 288, 305, 560, 564], [20, 288, 305, 561, 563], [20, 288, 305, 562, 562]]

theorem slice1140 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1140 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1140 (MostafaFinal.strict_of_compact code1140 adj1140 witness1140
    scaled1140 2 adjChecked1140.symm bfs1140 scores1140 margin1140)
  (scoresOn_cons decoded1141 (MostafaFinal.strict_of_compact code1141 adj1141 witness1141
    scaled1141 2 adjChecked1141.symm bfs1141 scores1141 margin1141)
  (scoresOn_cons decoded1142 (MostafaFinal.strict_of_compact code1142 adj1142 witness1142
    scaled1142 2 adjChecked1142.symm bfs1142 scores1142 margin1142)
  (scoresOn_cons decoded1143 (MostafaFinal.strict_of_compact code1143 adj1143 witness1143
    scaled1143 6 adjChecked1143.symm bfs1143 scores1143 margin1143)
  (scoresOn_cons decoded1144 (MostafaFinal.strict_of_compact code1144 adj1144 witness1144
    scaled1144 2 adjChecked1144.symm bfs1144 scores1144 margin1144)
  (scoresOn_cons decoded1145 (MostafaFinal.strict_of_compact code1145 adj1145 witness1145
    scaled1145 6 adjChecked1145.symm bfs1145 scores1145 margin1145)
  (scoresOn_cons decoded1146 (MostafaFinal.strict_of_compact code1146 adj1146 witness1146
    scaled1146 2 adjChecked1146.symm bfs1146 scores1146 margin1146)
  (scoresOn_cons decoded1147 (MostafaFinal.strict_of_compact code1147 adj1147 witness1147
    scaled1147 2 adjChecked1147.symm bfs1147 scores1147 margin1147)
  (scoresOn_cons decoded1148 (MostafaFinal.strict_of_compact code1148 adj1148 witness1148
    scaled1148 2 adjChecked1148.symm bfs1148 scores1148 margin1148)
  (scoresOn_cons decoded1149 (MostafaFinal.strict_of_compact code1149 adj1149 witness1149
    scaled1149 6 adjChecked1149.symm bfs1149 scores1149 margin1149)
  (scoresOn_cons decoded1150 (MostafaFinal.strict_of_compact code1150 adj1150 witness1150
    scaled1150 2 adjChecked1150.symm bfs1150 scores1150 margin1150)
  (scoresOn_cons decoded1151 (MostafaFinal.strict_of_compact code1151 adj1151 witness1151
    scaled1151 6 adjChecked1151.symm bfs1151 scores1151 margin1151)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1140N12Extra
