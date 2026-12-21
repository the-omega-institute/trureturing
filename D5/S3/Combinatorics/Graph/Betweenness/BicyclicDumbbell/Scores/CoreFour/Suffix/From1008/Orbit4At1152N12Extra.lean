/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1152N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1152 through 1163. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1152N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1152 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 2, 0, 3].get⟩

private def adj1152 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 8, 12], [3, 9], [2, 8], [5, 7], [2, 6], [4, 11], [10, 12], [5, 11]]

private def witness1152 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (4, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (2, 1), (5, 1), (4, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1152 : Vector Nat 13 := #v[0, 22, 75, 40, 55, 25, 54, 12, 5, 64, 15, 2, 5]

private theorem bfs1152 : bfsCheck 13 (adjData adj1152) (witnessData witness1152) = true := Eq.refl true

private theorem scores1152 : scoresCheck 13 2 (witnessData witness1152) scaled1152.toList = true := Eq.refl true

private theorem margin1152 : marginCheck 13 (adjData adj1152) scaled1152.toList = true := Eq.refl true

private def vertices1152 : Vector code1152.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1152.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1152.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1152.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1152.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1152.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1152.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1152.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1152.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1152.extra 4))⟩]

private def edges1152 : List (code1152.Vertex × code1152.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1152.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1152.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1152.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1152.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1152.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1152.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1152.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1152.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1152.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1152.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1152.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1152.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1152.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1152.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1152.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1152.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1152.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1152.extra 4))⟩, Sum.inl 3)]

private theorem increasing1152 : MostafaCompact.increasing (vertices1152.toList.map (vertexKey code1152)) = true := Eq.refl true

private theorem verticesChecked1152 : (letI := codeOrder code1152; vertexVector code1152.Vertex) = vertices1152 :=
  vertexVector_of_increasing code1152 vertices1152 increasing1152

private theorem edgesChecked1152 : ((orderedEdges code1152) == edges1152) = true := Eq.refl true

private theorem adjRaw1152 : ((predecessorsFrom code1152 vertices1152 edges1152).toList == adj1152.toList) = true := Eq.refl true

private theorem adjChecked1152 : (letI := codeOrder code1152; indexedPredecessors code1152.graph) = adj1152 := by
  rw [← predecessorsFrom_eq, verticesChecked1152, beq_iff_eq.mp edgesChecked1152]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1152)

private theorem serial1152 : serialCode code1152 = [20, 288, 306, 560, 563] := Eq.refl [20, 288, 306, 560, 563]

private theorem decoded1152 : decodeKey 4 [20, 288, 306, 560, 563] = some code1152 := by
  rw [← serial1152]
  exact decodeKey_serial code1152 (by decide) (by decide +kernel)

private def code1153 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 2, 1, 2].get⟩

private def adj1153 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 10, 11], [8, 10, 12], [3, 9], [2, 8], [5, 7], [2, 6], [4, 5], [4, 12], [5, 11]]

private def witness1153 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 2), (3, 1), (6, 1), (7, 1), (4, 1), (7, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 2), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (6, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (5, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (0, 1), (5, 2), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 2), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1153 : Vector Nat 13 := #v[0, 22, 76, 40, 47, 12, 54, 19, 11, 64, 9, 14, 4]

private theorem bfs1153 : bfsCheck 13 (adjData adj1153) (witnessData witness1153) = true := Eq.refl true

private theorem scores1153 : scoresCheck 13 2 (witnessData witness1153) scaled1153.toList = true := Eq.refl true

private theorem margin1153 : marginCheck 13 (adjData adj1153) scaled1153.toList = true := Eq.refl true

private def vertices1153 : Vector code1153.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1153.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1153.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1153.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1153.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1153.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1153.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1153.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1153.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1153.extra 4))⟩]

private def edges1153 : List (code1153.Vertex × code1153.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1153.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1153.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1153.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1153.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1153.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1153.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1153.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1153.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1153.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1153.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1153.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1153.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1153.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1153.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1153.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1153.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1153.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1153.extra 4))⟩, Sum.inl 3)]

private theorem increasing1153 : MostafaCompact.increasing (vertices1153.toList.map (vertexKey code1153)) = true := Eq.refl true

private theorem verticesChecked1153 : (letI := codeOrder code1153; vertexVector code1153.Vertex) = vertices1153 :=
  vertexVector_of_increasing code1153 vertices1153 increasing1153

private theorem edgesChecked1153 : ((orderedEdges code1153) == edges1153) = true := Eq.refl true

private theorem adjRaw1153 : ((predecessorsFrom code1153 vertices1153 edges1153).toList == adj1153.toList) = true := Eq.refl true

private theorem adjChecked1153 : (letI := codeOrder code1153; indexedPredecessors code1153.graph) = adj1153 := by
  rw [← predecessorsFrom_eq, verticesChecked1153, beq_iff_eq.mp edgesChecked1153]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1153)

private theorem serial1153 : serialCode code1153 = [20, 288, 306, 561, 562] := Eq.refl [20, 288, 306, 561, 562]

private theorem decoded1153 : decodeKey 4 [20, 288, 306, 561, 562] = some code1153 := by
  rw [← serial1153]
  exact decodeKey_serial code1153 (by decide) (by decide +kernel)

private def code1154 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 3, 0, 2].get⟩

private def adj1154 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 11], [4, 9, 12], [3, 10], [2, 8], [7, 9], [5, 8], [2, 6], [4, 12], [5, 11]]

private def witness1154 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (8, 2), (4, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (7, 2), (3, 1), (6, 1), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 3), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (1, 1), (0, 1), (4, 2), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 1), (4, 3), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (1, 1), (5, 2), (4, 3), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1)]]

private def scaled1154 : Vector Nat 13 := #v[0, 66, 234, 120, 149, 74, 162, 59, 29, 24, 192, 23, 8]

private theorem bfs1154 : bfsCheck 13 (adjData adj1154) (witnessData witness1154) = true := Eq.refl true

private theorem scores1154 : scoresCheck 13 6 (witnessData witness1154) scaled1154.toList = true := Eq.refl true

private theorem margin1154 : marginCheck 13 (adjData adj1154) scaled1154.toList = true := Eq.refl true

private def vertices1154 : Vector code1154.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1154.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1154.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1154.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1154.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1154.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1154.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1154.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1154.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1154.extra 4))⟩]

private def edges1154 : List (code1154.Vertex × code1154.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1154.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1154.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1154.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1154.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1154.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1154.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1154.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1154.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1154.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1154.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1154.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1154.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1154.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1154.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1154.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1154.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1154.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1154.extra 4))⟩, Sum.inl 3)]

private theorem increasing1154 : MostafaCompact.increasing (vertices1154.toList.map (vertexKey code1154)) = true := Eq.refl true

private theorem verticesChecked1154 : (letI := codeOrder code1154; vertexVector code1154.Vertex) = vertices1154 :=
  vertexVector_of_increasing code1154 vertices1154 increasing1154

private theorem edgesChecked1154 : ((orderedEdges code1154) == edges1154) = true := Eq.refl true

private theorem adjRaw1154 : ((predecessorsFrom code1154 vertices1154 edges1154).toList == adj1154.toList) = true := Eq.refl true

private theorem adjChecked1154 : (letI := codeOrder code1154; indexedPredecessors code1154.graph) = adj1154 := by
  rw [← predecessorsFrom_eq, verticesChecked1154, beq_iff_eq.mp edgesChecked1154]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1154)

private theorem serial1154 : serialCode code1154 = [20, 288, 307, 560, 562] := Eq.refl [20, 288, 307, 560, 562]

private theorem decoded1154 : decodeKey 4 [20, 288, 307, 560, 562] = some code1154 := by
  rw [← serial1154]
  exact decodeKey_serial code1154 (by decide) (by decide +kernel)

private def code1155 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 3, 1, 1].get⟩

private def adj1155 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 11, 12], [9, 11, 12], [3, 10], [2, 8], [7, 9], [5, 8], [2, 6], [4, 5], [4, 5]]

private def witness1155 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 2), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 2), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 2), (3, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (0, 1), (5, 2), (3, 1), (2, 1), (1, 1), (4, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 2), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 2), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 2), (0, 1)]]

private def scaled1155 : Vector Nat 13 := #v[0, 22, 78, 40, 41, 11, 54, 26, 16, 8, 64, 8, 8]

private theorem bfs1155 : bfsCheck 13 (adjData adj1155) (witnessData witness1155) = true := Eq.refl true

private theorem scores1155 : scoresCheck 13 2 (witnessData witness1155) scaled1155.toList = true := Eq.refl true

private theorem margin1155 : marginCheck 13 (adjData adj1155) scaled1155.toList = true := Eq.refl true

private def vertices1155 : Vector code1155.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1155.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1155.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1155.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1155.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1155.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1155.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1155.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1155.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1155.extra 4))⟩]

private def edges1155 : List (code1155.Vertex × code1155.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1155.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1155.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1155.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1155.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1155.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1155.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1155.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1155.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1155.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1155.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1155.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1155.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1155.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1155.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1155.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1155.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1155.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1155.extra 4))⟩, Sum.inl 3)]

private theorem increasing1155 : MostafaCompact.increasing (vertices1155.toList.map (vertexKey code1155)) = true := Eq.refl true

private theorem verticesChecked1155 : (letI := codeOrder code1155; vertexVector code1155.Vertex) = vertices1155 :=
  vertexVector_of_increasing code1155 vertices1155 increasing1155

private theorem edgesChecked1155 : ((orderedEdges code1155) == edges1155) = true := Eq.refl true

private theorem adjRaw1155 : ((predecessorsFrom code1155 vertices1155 edges1155).toList == adj1155.toList) = true := Eq.refl true

private theorem adjChecked1155 : (letI := codeOrder code1155; indexedPredecessors code1155.graph) = adj1155 := by
  rw [← predecessorsFrom_eq, verticesChecked1155, beq_iff_eq.mp edgesChecked1155]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1155)

private theorem serial1155 : serialCode code1155 = [20, 288, 307, 561, 561] := Eq.refl [20, 288, 307, 561, 561]

private theorem decoded1155 : decodeKey 4 [20, 288, 307, 561, 561] = some code1155 := by
  rw [← serial1155]
  exact decodeKey_serial code1155 (by decide) (by decide +kernel)

private def code1156 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 0, 3].get⟩

private def adj1156 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 6, 10], [2, 4], [4, 8, 12], [3, 9], [2, 6], [2, 7], [4, 11], [10, 12], [6, 11]]

private def witness1156 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (2, 1), (6, 2), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1156 : Vector Nat 13 := #v[0, 22, 72, 40, 30, 30, 30, 54, 30, 64, 10, 2, 10]

private theorem bfs1156 : bfsCheck 13 (adjData adj1156) (witnessData witness1156) = true := Eq.refl true

private theorem scores1156 : scoresCheck 13 2 (witnessData witness1156) scaled1156.toList = true := Eq.refl true

private theorem margin1156 : marginCheck 13 (adjData adj1156) scaled1156.toList = true := Eq.refl true

private def vertices1156 : Vector code1156.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1156.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1156.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1156.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1156.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1156.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1156.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1156.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1156.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1156.extra 4))⟩]

private def edges1156 : List (code1156.Vertex × code1156.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1156.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1156.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1156.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1156.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1156.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1156.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1156.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1156.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1156.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1156.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1156.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1156.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1156.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1156.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1156.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1156.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1156.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1156.extra 4))⟩, Sum.inl 3)]

private theorem increasing1156 : MostafaCompact.increasing (vertices1156.toList.map (vertexKey code1156)) = true := Eq.refl true

private theorem verticesChecked1156 : (letI := codeOrder code1156; vertexVector code1156.Vertex) = vertices1156 :=
  vertexVector_of_increasing code1156 vertices1156 increasing1156

private theorem edgesChecked1156 : ((orderedEdges code1156) == edges1156) = true := Eq.refl true

private theorem adjRaw1156 : ((predecessorsFrom code1156 vertices1156 edges1156).toList == adj1156.toList) = true := Eq.refl true

private theorem adjChecked1156 : (letI := codeOrder code1156; indexedPredecessors code1156.graph) = adj1156 := by
  rw [← predecessorsFrom_eq, verticesChecked1156, beq_iff_eq.mp edgesChecked1156]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1156)

private theorem serial1156 : serialCode code1156 = [20, 289, 305, 560, 563] := Eq.refl [20, 289, 305, 560, 563]

private theorem decoded1156 : decodeKey 4 [20, 289, 305, 560, 563] = some code1156 := by
  rw [← serial1156]
  exact decodeKey_serial code1156 (by decide) (by decide +kernel)

private def code1157 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 1, 2].get⟩

private def adj1157 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 10, 11], [2, 4], [8, 10, 12], [3, 9], [2, 6], [2, 7], [4, 6], [4, 12], [6, 11]]

private def witness1157 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 2), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 2), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 2), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 2), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 2), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (4, 1), (4, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (0, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1157 : Vector Nat 13 := #v[0, 22, 74, 40, 27, 31, 27, 54, 31, 64, 4, 4, 4]

private theorem bfs1157 : bfsCheck 13 (adjData adj1157) (witnessData witness1157) = true := Eq.refl true

private theorem scores1157 : scoresCheck 13 2 (witnessData witness1157) scaled1157.toList = true := Eq.refl true

private theorem margin1157 : marginCheck 13 (adjData adj1157) scaled1157.toList = true := Eq.refl true

private def vertices1157 : Vector code1157.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1157.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1157.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1157.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1157.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1157.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1157.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1157.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1157.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1157.extra 4))⟩]

private def edges1157 : List (code1157.Vertex × code1157.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1157.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1157.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1157.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1157.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1157.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1157.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1157.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1157.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1157.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1157.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1157.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1157.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1157.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1157.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1157.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1157.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1157.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1157.extra 4))⟩, Sum.inl 3)]

private theorem increasing1157 : MostafaCompact.increasing (vertices1157.toList.map (vertexKey code1157)) = true := Eq.refl true

private theorem verticesChecked1157 : (letI := codeOrder code1157; vertexVector code1157.Vertex) = vertices1157 :=
  vertexVector_of_increasing code1157 vertices1157 increasing1157

private theorem edgesChecked1157 : ((orderedEdges code1157) == edges1157) = true := Eq.refl true

private theorem adjRaw1157 : ((predecessorsFrom code1157 vertices1157 edges1157).toList == adj1157.toList) = true := Eq.refl true

private theorem adjChecked1157 : (letI := codeOrder code1157; indexedPredecessors code1157.graph) = adj1157 := by
  rw [← predecessorsFrom_eq, verticesChecked1157, beq_iff_eq.mp edgesChecked1157]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1157)

private theorem serial1157 : serialCode code1157 = [20, 289, 305, 561, 562] := Eq.refl [20, 289, 305, 561, 562]

private theorem decoded1157 : decodeKey 4 [20, 289, 305, 561, 562] = some code1157 := by
  rw [← serial1157]
  exact decodeKey_serial code1157 (by decide) (by decide +kernel)

private def code1158 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 2, 0, 2].get⟩

private def adj1158 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 11], [2, 4], [4, 9, 12], [3, 10], [2, 9], [6, 8], [2, 7], [4, 12], [6, 11]]

private def witness1158 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 2), (3, 1), (6, 1), (7, 1), (4, 1), (8, 1), (9, 3)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 2), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1), (8, 3)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1), (7, 3)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (0, 1), (5, 2), (2, 1), (1, 1), (4, 2), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1), (6, 3)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 3), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (5, 3)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 2), (5, 1), (4, 3), (3, 2), (4, 1), (0, 1), (1, 1)], #v[(9, 3), (8, 3), (4, 3), (7, 3), (2, 2), (3, 2), (1, 1), (6, 3), (3, 1), (2, 1), (5, 3), (1, 1), (0, 1)]]

private def scaled1158 : Vector Nat 13 := #v[0, 66, 224, 120, 109, 119, 64, 162, 69, 49, 192, 18, 8]

private theorem bfs1158 : bfsCheck 13 (adjData adj1158) (witnessData witness1158) = true := Eq.refl true

private theorem scores1158 : scoresCheck 13 6 (witnessData witness1158) scaled1158.toList = true := Eq.refl true

private theorem margin1158 : marginCheck 13 (adjData adj1158) scaled1158.toList = true := Eq.refl true

private def vertices1158 : Vector code1158.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1158.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1158.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1158.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1158.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1158.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1158.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1158.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1158.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1158.extra 4))⟩]

private def edges1158 : List (code1158.Vertex × code1158.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1158.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1158.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1158.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1158.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1158.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1158.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1158.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1158.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1158.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1158.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1158.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1158.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1158.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1158.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1158.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1158.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1158.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1158.extra 4))⟩, Sum.inl 3)]

private theorem increasing1158 : MostafaCompact.increasing (vertices1158.toList.map (vertexKey code1158)) = true := Eq.refl true

private theorem verticesChecked1158 : (letI := codeOrder code1158; vertexVector code1158.Vertex) = vertices1158 :=
  vertexVector_of_increasing code1158 vertices1158 increasing1158

private theorem edgesChecked1158 : ((orderedEdges code1158) == edges1158) = true := Eq.refl true

private theorem adjRaw1158 : ((predecessorsFrom code1158 vertices1158 edges1158).toList == adj1158.toList) = true := Eq.refl true

private theorem adjChecked1158 : (letI := codeOrder code1158; indexedPredecessors code1158.graph) = adj1158 := by
  rw [← predecessorsFrom_eq, verticesChecked1158, beq_iff_eq.mp edgesChecked1158]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1158)

private theorem serial1158 : serialCode code1158 = [20, 289, 306, 560, 562] := Eq.refl [20, 289, 306, 560, 562]

private theorem decoded1158 : decodeKey 4 [20, 289, 306, 560, 562] = some code1158 := by
  rw [← serial1158]
  exact decodeKey_serial code1158 (by decide) (by decide +kernel)

private def code1159 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 2, 1, 1].get⟩

private def adj1159 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 11, 12], [2, 4], [9, 11, 12], [3, 10], [2, 9], [6, 8], [2, 7], [4, 6], [4, 6]]

private def witness1159 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (4, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1), (3, 1), (3, 2), (3, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 2), (3, 2), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 2), (0, 1)]]

private def scaled1159 : Vector Nat 13 := #v[0, 22, 76, 40, 31, 38, 11, 54, 26, 18, 64, 3, 3]

private theorem bfs1159 : bfsCheck 13 (adjData adj1159) (witnessData witness1159) = true := Eq.refl true

private theorem scores1159 : scoresCheck 13 2 (witnessData witness1159) scaled1159.toList = true := Eq.refl true

private theorem margin1159 : marginCheck 13 (adjData adj1159) scaled1159.toList = true := Eq.refl true

private def vertices1159 : Vector code1159.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1159.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1159.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1159.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1159.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1159.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1159.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1159.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1159.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1159.extra 4))⟩]

private def edges1159 : List (code1159.Vertex × code1159.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1159.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1159.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1159.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1159.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1159.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1159.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1159.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1159.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1159.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1159.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1159.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1159.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1159.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1159.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1159.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1159.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1159.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1159.extra 4))⟩, Sum.inl 3)]

private theorem increasing1159 : MostafaCompact.increasing (vertices1159.toList.map (vertexKey code1159)) = true := Eq.refl true

private theorem verticesChecked1159 : (letI := codeOrder code1159; vertexVector code1159.Vertex) = vertices1159 :=
  vertexVector_of_increasing code1159 vertices1159 increasing1159

private theorem edgesChecked1159 : ((orderedEdges code1159) == edges1159) = true := Eq.refl true

private theorem adjRaw1159 : ((predecessorsFrom code1159 vertices1159 edges1159).toList == adj1159.toList) = true := Eq.refl true

private theorem adjChecked1159 : (letI := codeOrder code1159; indexedPredecessors code1159.graph) = adj1159 := by
  rw [← predecessorsFrom_eq, verticesChecked1159, beq_iff_eq.mp edgesChecked1159]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1159)

private theorem serial1159 : serialCode code1159 = [20, 289, 306, 561, 561] := Eq.refl [20, 289, 306, 561, 561]

private theorem decoded1159 : decodeKey 4 [20, 289, 306, 561, 561] = some code1159 := by
  rw [← serial1159]
  exact decodeKey_serial code1159 (by decide) (by decide +kernel)

private def code1160 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 0, 4].get⟩

private def adj1160 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 8], [1, 6], [2, 5, 9], [2, 4, 12], [3, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [5, 11]]

private def witness1160 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (5, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (4, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 2), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 2), (2, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1160 : Vector Nat 13 := #v[0, 22, 72, 40, 32, 32, 54, 64, 70, 18, 4, 4, 18]

private theorem bfs1160 : bfsCheck 13 (adjData adj1160) (witnessData witness1160) = true := Eq.refl true

private theorem scores1160 : scoresCheck 13 2 (witnessData witness1160) scaled1160.toList = true := Eq.refl true

private theorem margin1160 : marginCheck 13 (adjData adj1160) scaled1160.toList = true := Eq.refl true

private def vertices1160 : Vector code1160.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1160.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1160.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1160.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1160.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1160.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1160.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1160.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1160.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1160.extra 4))⟩]

private def edges1160 : List (code1160.Vertex × code1160.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1160.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1160.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1160.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1160.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1160.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1160.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1160.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1160.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1160.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1160.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1160.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1160.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1160.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1160.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1160.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1160.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1160.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1160.extra 4))⟩, Sum.inl 3)]

private theorem increasing1160 : MostafaCompact.increasing (vertices1160.toList.map (vertexKey code1160)) = true := Eq.refl true

private theorem verticesChecked1160 : (letI := codeOrder code1160; vertexVector code1160.Vertex) = vertices1160 :=
  vertexVector_of_increasing code1160 vertices1160 increasing1160

private theorem edgesChecked1160 : ((orderedEdges code1160) == edges1160) = true := Eq.refl true

private theorem adjRaw1160 : ((predecessorsFrom code1160 vertices1160 edges1160).toList == adj1160.toList) = true := Eq.refl true

private theorem adjChecked1160 : (letI := codeOrder code1160; indexedPredecessors code1160.graph) = adj1160 := by
  rw [← predecessorsFrom_eq, verticesChecked1160, beq_iff_eq.mp edgesChecked1160]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1160)

private theorem serial1160 : serialCode code1160 = [21, 288, 304, 560, 564] := Eq.refl [21, 288, 304, 560, 564]

private theorem decoded1160 : decodeKey 4 [21, 288, 304, 560, 564] = some code1160 := by
  rw [← serial1160]
  exact decodeKey_serial code1160 (by decide) (by decide +kernel)

private def code1161 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 1, 3].get⟩

private def adj1161 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 9], [1, 6], [2, 8, 10], [2, 8, 12], [3, 7], [6, 9], [4, 5], [2, 7], [4, 11], [10, 12], [5, 11]]

private def witness1161 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 2), (5, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 2), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 2), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 2), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 3)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (0, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 3), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 2), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (1, 1), (5, 2), (4, 2), (0, 1), (3, 2), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (3, 3), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (2, 1), (6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 3), (1, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1161 : Vector Nat 13 := #v[0, 66, 223, 120, 97, 97, 162, 192, 7, 210, 32, 10, 32]

private theorem bfs1161 : bfsCheck 13 (adjData adj1161) (witnessData witness1161) = true := Eq.refl true

private theorem scores1161 : scoresCheck 13 6 (witnessData witness1161) scaled1161.toList = true := Eq.refl true

private theorem margin1161 : marginCheck 13 (adjData adj1161) scaled1161.toList = true := Eq.refl true

private def vertices1161 : Vector code1161.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1161.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1161.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1161.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1161.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1161.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1161.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1161.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1161.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1161.extra 4))⟩]

private def edges1161 : List (code1161.Vertex × code1161.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1161.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1161.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1161.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1161.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1161.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1161.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1161.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1161.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1161.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1161.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1161.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1161.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1161.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1161.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1161.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1161.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1161.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1161.extra 4))⟩, Sum.inl 3)]

private theorem increasing1161 : MostafaCompact.increasing (vertices1161.toList.map (vertexKey code1161)) = true := Eq.refl true

private theorem verticesChecked1161 : (letI := codeOrder code1161; vertexVector code1161.Vertex) = vertices1161 :=
  vertexVector_of_increasing code1161 vertices1161 increasing1161

private theorem edgesChecked1161 : ((orderedEdges code1161) == edges1161) = true := Eq.refl true

private theorem adjRaw1161 : ((predecessorsFrom code1161 vertices1161 edges1161).toList == adj1161.toList) = true := Eq.refl true

private theorem adjChecked1161 : (letI := codeOrder code1161; indexedPredecessors code1161.graph) = adj1161 := by
  rw [← predecessorsFrom_eq, verticesChecked1161, beq_iff_eq.mp edgesChecked1161]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1161)

private theorem serial1161 : serialCode code1161 = [21, 288, 304, 561, 563] := Eq.refl [21, 288, 304, 561, 563]

private theorem decoded1161 : decodeKey 4 [21, 288, 304, 561, 563] = some code1161 := by
  rw [← serial1161]
  exact decodeKey_serial code1161 (by decide) (by decide +kernel)

private def code1162 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 2, 2].get⟩

private def adj1162 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 10], [1, 6], [2, 8, 11], [2, 9, 12], [3, 7], [6, 10], [4, 9], [5, 8], [2, 7], [4, 12], [5, 11]]

private def witness1162 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 1), (8, 1), (5, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 1), (7, 1), (4, 1), (7, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 1), (6, 1), (3, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 1), (5, 1), (2, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 1), (4, 1), (1, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled1162 : Vector Nat 13 := #v[0, 22, 74, 40, 32, 32, 54, 64, 3, 3, 70, 3, 3]

private theorem bfs1162 : bfsCheck 13 (adjData adj1162) (witnessData witness1162) = true := Eq.refl true

private theorem scores1162 : scoresCheck 13 2 (witnessData witness1162) scaled1162.toList = true := Eq.refl true

private theorem margin1162 : marginCheck 13 (adjData adj1162) scaled1162.toList = true := Eq.refl true

private def vertices1162 : Vector code1162.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1162.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1162.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1162.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1162.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1162.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1162.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1162.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1162.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1162.extra 4))⟩]

private def edges1162 : List (code1162.Vertex × code1162.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1162.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1162.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1162.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1162.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1162.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1162.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1162.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1162.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1162.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1162.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1162.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1162.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1162.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1162.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1162.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1162.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1162.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1162.extra 4))⟩, Sum.inl 3)]

private theorem increasing1162 : MostafaCompact.increasing (vertices1162.toList.map (vertexKey code1162)) = true := Eq.refl true

private theorem verticesChecked1162 : (letI := codeOrder code1162; vertexVector code1162.Vertex) = vertices1162 :=
  vertexVector_of_increasing code1162 vertices1162 increasing1162

private theorem edgesChecked1162 : ((orderedEdges code1162) == edges1162) = true := Eq.refl true

private theorem adjRaw1162 : ((predecessorsFrom code1162 vertices1162 edges1162).toList == adj1162.toList) = true := Eq.refl true

private theorem adjChecked1162 : (letI := codeOrder code1162; indexedPredecessors code1162.graph) = adj1162 := by
  rw [← predecessorsFrom_eq, verticesChecked1162, beq_iff_eq.mp edgesChecked1162]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1162)

private theorem serial1162 : serialCode code1162 = [21, 288, 304, 562, 562] := Eq.refl [21, 288, 304, 562, 562]

private theorem decoded1162 : decodeKey 4 [21, 288, 304, 562, 562] = some code1162 := by
  rw [← serial1162]
  exact decodeKey_serial code1162 (by decide) (by decide +kernel)

private def code1163 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 0, 3].get⟩

private def adj1163 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 7, 12], [3, 8], [2, 5], [6, 9], [2, 8], [4, 11], [10, 12], [5, 11]]

private def witness1163 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 2), (3, 1), (7, 1), (4, 1), (5, 1), (8, 1), (9, 1), (9, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 2), (2, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 1), (8, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 2), (1, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (0, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (0, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (1, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (2, 1), (6, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1163 : Vector Nat 13 := #v[0, 22, 74, 40, 46, 22, 54, 14, 64, 70, 16, 2, 4]

private theorem bfs1163 : bfsCheck 13 (adjData adj1163) (witnessData witness1163) = true := Eq.refl true

private theorem scores1163 : scoresCheck 13 2 (witnessData witness1163) scaled1163.toList = true := Eq.refl true

private theorem margin1163 : marginCheck 13 (adjData adj1163) scaled1163.toList = true := Eq.refl true

private def vertices1163 : Vector code1163.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1163.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1163.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1163.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1163.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1163.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1163.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1163.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1163.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1163.extra 4))⟩]

private def edges1163 : List (code1163.Vertex × code1163.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1163.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1163.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1163.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1163.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1163.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1163.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1163.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1163.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1163.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1163.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1163.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1163.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1163.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1163.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1163.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1163.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1163.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1163.extra 4))⟩, Sum.inl 3)]

private theorem increasing1163 : MostafaCompact.increasing (vertices1163.toList.map (vertexKey code1163)) = true := Eq.refl true

private theorem verticesChecked1163 : (letI := codeOrder code1163; vertexVector code1163.Vertex) = vertices1163 :=
  vertexVector_of_increasing code1163 vertices1163 increasing1163

private theorem edgesChecked1163 : ((orderedEdges code1163) == edges1163) = true := Eq.refl true

private theorem adjRaw1163 : ((predecessorsFrom code1163 vertices1163 edges1163).toList == adj1163.toList) = true := Eq.refl true

private theorem adjChecked1163 : (letI := codeOrder code1163; indexedPredecessors code1163.graph) = adj1163 := by
  rw [← predecessorsFrom_eq, verticesChecked1163, beq_iff_eq.mp edgesChecked1163]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1163)

private theorem serial1163 : serialCode code1163 = [21, 288, 305, 560, 563] := Eq.refl [21, 288, 305, 560, 563]

private theorem decoded1163 : decodeKey 4 [21, 288, 305, 560, 563] = some code1163 := by
  rw [← serial1163]
  exact decodeKey_serial code1163 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1152).take 12 = [[20, 288, 306, 560, 563], [20, 288, 306, 561, 562], [20, 288, 307, 560, 562], [20, 288, 307, 561, 561], [20, 289, 305, 560, 563], [20, 289, 305, 561, 562], [20, 289, 306, 560, 562], [20, 289, 306, 561, 561], [21, 288, 304, 560, 564], [21, 288, 304, 561, 563], [21, 288, 304, 562, 562], [21, 288, 305, 560, 563]] :=
  Eq.refl [[20, 288, 306, 560, 563], [20, 288, 306, 561, 562], [20, 288, 307, 560, 562], [20, 288, 307, 561, 561], [20, 289, 305, 560, 563], [20, 289, 305, 561, 562], [20, 289, 306, 560, 562], [20, 289, 306, 561, 561], [21, 288, 304, 560, 564], [21, 288, 304, 561, 563], [21, 288, 304, 562, 562], [21, 288, 305, 560, 563]]

theorem slice1152 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1152 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1152 (MostafaFinal.strict_of_compact code1152 adj1152 witness1152
    scaled1152 2 adjChecked1152.symm bfs1152 scores1152 margin1152)
  (scoresOn_cons decoded1153 (MostafaFinal.strict_of_compact code1153 adj1153 witness1153
    scaled1153 2 adjChecked1153.symm bfs1153 scores1153 margin1153)
  (scoresOn_cons decoded1154 (MostafaFinal.strict_of_compact code1154 adj1154 witness1154
    scaled1154 6 adjChecked1154.symm bfs1154 scores1154 margin1154)
  (scoresOn_cons decoded1155 (MostafaFinal.strict_of_compact code1155 adj1155 witness1155
    scaled1155 2 adjChecked1155.symm bfs1155 scores1155 margin1155)
  (scoresOn_cons decoded1156 (MostafaFinal.strict_of_compact code1156 adj1156 witness1156
    scaled1156 2 adjChecked1156.symm bfs1156 scores1156 margin1156)
  (scoresOn_cons decoded1157 (MostafaFinal.strict_of_compact code1157 adj1157 witness1157
    scaled1157 2 adjChecked1157.symm bfs1157 scores1157 margin1157)
  (scoresOn_cons decoded1158 (MostafaFinal.strict_of_compact code1158 adj1158 witness1158
    scaled1158 6 adjChecked1158.symm bfs1158 scores1158 margin1158)
  (scoresOn_cons decoded1159 (MostafaFinal.strict_of_compact code1159 adj1159 witness1159
    scaled1159 2 adjChecked1159.symm bfs1159 scores1159 margin1159)
  (scoresOn_cons decoded1160 (MostafaFinal.strict_of_compact code1160 adj1160 witness1160
    scaled1160 2 adjChecked1160.symm bfs1160 scores1160 margin1160)
  (scoresOn_cons decoded1161 (MostafaFinal.strict_of_compact code1161 adj1161 witness1161
    scaled1161 6 adjChecked1161.symm bfs1161 scores1161 margin1161)
  (scoresOn_cons decoded1162 (MostafaFinal.strict_of_compact code1162 adj1162 witness1162
    scaled1162 2 adjChecked1162.symm bfs1162 scores1162 margin1162)
  (scoresOn_cons decoded1163 (MostafaFinal.strict_of_compact code1163 adj1163 witness1163
    scaled1163 2 adjChecked1163.symm bfs1163 scores1163 margin1163)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1152N12Extra
