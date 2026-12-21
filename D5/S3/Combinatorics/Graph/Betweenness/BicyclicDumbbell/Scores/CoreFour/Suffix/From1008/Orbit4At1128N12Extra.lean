/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1128N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1128 through 1139. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1128N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1128 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 1, 4].get⟩

private def adj1128 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [7, 8, 12], [2, 3], [2, 5], [4, 5], [4, 10], [9, 11], [10, 12], [5, 11]]

private def witness1128 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1128 : Vector Nat 13 := #v[0, 22, 69, 40, 44, 28, 54, 25, 6, 22, 11, 7, 14]

private theorem bfs1128 : bfsCheck 13 (adjData adj1128) (witnessData witness1128) = true := Eq.refl true

private theorem scores1128 : scoresCheck 13 2 (witnessData witness1128) scaled1128.toList = true := Eq.refl true

private theorem margin1128 : marginCheck 13 (adjData adj1128) scaled1128.toList = true := Eq.refl true

private def vertices1128 : Vector code1128.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1128.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1128.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1128.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1128.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1128.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1128.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1128.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1128.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1128.extra 4))⟩]

private def edges1128 : List (code1128.Vertex × code1128.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1128.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1128.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1128.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1128.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1128.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1128.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1128.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1128.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1128.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1128.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1128.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1128.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1128.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1128.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1128.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1128.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1128.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1128.extra 4))⟩, Sum.inl 3)]

private theorem increasing1128 : MostafaCompact.increasing (vertices1128.toList.map (vertexKey code1128)) = true := Eq.refl true

private theorem verticesChecked1128 : (letI := codeOrder code1128; vertexVector code1128.Vertex) = vertices1128 :=
  vertexVector_of_increasing code1128 vertices1128 increasing1128

private theorem edgesChecked1128 : ((orderedEdges code1128) == edges1128) = true := Eq.refl true

private theorem adjRaw1128 : ((predecessorsFrom code1128 vertices1128 edges1128).toList == adj1128.toList) = true := Eq.refl true

private theorem adjChecked1128 : (letI := codeOrder code1128; indexedPredecessors code1128.graph) = adj1128 := by
  rw [← predecessorsFrom_eq, verticesChecked1128, beq_iff_eq.mp edgesChecked1128]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1128)

private theorem serial1128 : serialCode code1128 = [19, 288, 305, 561, 564] := Eq.refl [19, 288, 305, 561, 564]

private theorem decoded1128 : decodeKey 4 [19, 288, 305, 561, 564] = some code1128 := by
  rw [← serial1128]
  exact decodeKey_serial code1128 (by decide) (by decide +kernel)

private def code1129 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 2, 3].get⟩

private def adj1129 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 10], [7, 9, 12], [2, 3], [2, 5], [4, 9], [5, 8], [4, 11], [10, 12], [5, 11]]

private def witness1129 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1129 : Vector Nat 13 := #v[0, 22, 70, 40, 44, 28, 54, 26, 10, 6, 16, 6, 8]

private theorem bfs1129 : bfsCheck 13 (adjData adj1129) (witnessData witness1129) = true := Eq.refl true

private theorem scores1129 : scoresCheck 13 2 (witnessData witness1129) scaled1129.toList = true := Eq.refl true

private theorem margin1129 : marginCheck 13 (adjData adj1129) scaled1129.toList = true := Eq.refl true

private def vertices1129 : Vector code1129.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1129.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1129.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1129.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1129.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1129.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1129.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1129.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1129.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1129.extra 4))⟩]

private def edges1129 : List (code1129.Vertex × code1129.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1129.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1129.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1129.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1129.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1129.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1129.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1129.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1129.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1129.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1129.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1129.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1129.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1129.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1129.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1129.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1129.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1129.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1129.extra 4))⟩, Sum.inl 3)]

private theorem increasing1129 : MostafaCompact.increasing (vertices1129.toList.map (vertexKey code1129)) = true := Eq.refl true

private theorem verticesChecked1129 : (letI := codeOrder code1129; vertexVector code1129.Vertex) = vertices1129 :=
  vertexVector_of_increasing code1129 vertices1129 increasing1129

private theorem edgesChecked1129 : ((orderedEdges code1129) == edges1129) = true := Eq.refl true

private theorem adjRaw1129 : ((predecessorsFrom code1129 vertices1129 edges1129).toList == adj1129.toList) = true := Eq.refl true

private theorem adjChecked1129 : (letI := codeOrder code1129; indexedPredecessors code1129.graph) = adj1129 := by
  rw [← predecessorsFrom_eq, verticesChecked1129, beq_iff_eq.mp edgesChecked1129]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1129)

private theorem serial1129 : serialCode code1129 = [19, 288, 305, 562, 563] := Eq.refl [19, 288, 305, 562, 563]

private theorem decoded1129 : decodeKey 4 [19, 288, 305, 562, 563] = some code1129 := by
  rw [← serial1129]
  exact decodeKey_serial code1129 (by decide) (by decide +kernel)

private def code1130 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 0, 4].get⟩

private def adj1130 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 8, 12], [2, 3], [2, 8], [5, 7], [4, 10], [9, 11], [10, 12], [5, 11]]

private def witness1130 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 2), (4, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1130 : Vector Nat 13 := #v[0, 22, 70, 40, 61, 33, 54, 10, 6, 22, 9, 5, 14]

private theorem bfs1130 : bfsCheck 13 (adjData adj1130) (witnessData witness1130) = true := Eq.refl true

private theorem scores1130 : scoresCheck 13 2 (witnessData witness1130) scaled1130.toList = true := Eq.refl true

private theorem margin1130 : marginCheck 13 (adjData adj1130) scaled1130.toList = true := Eq.refl true

private def vertices1130 : Vector code1130.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1130.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1130.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1130.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1130.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1130.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1130.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1130.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1130.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1130.extra 4))⟩]

private def edges1130 : List (code1130.Vertex × code1130.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1130.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1130.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1130.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1130.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1130.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1130.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1130.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1130.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1130.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1130.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1130.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1130.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1130.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1130.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1130.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1130.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1130.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1130.extra 4))⟩, Sum.inl 3)]

private theorem increasing1130 : MostafaCompact.increasing (vertices1130.toList.map (vertexKey code1130)) = true := Eq.refl true

private theorem verticesChecked1130 : (letI := codeOrder code1130; vertexVector code1130.Vertex) = vertices1130 :=
  vertexVector_of_increasing code1130 vertices1130 increasing1130

private theorem edgesChecked1130 : ((orderedEdges code1130) == edges1130) = true := Eq.refl true

private theorem adjRaw1130 : ((predecessorsFrom code1130 vertices1130 edges1130).toList == adj1130.toList) = true := Eq.refl true

private theorem adjChecked1130 : (letI := codeOrder code1130; indexedPredecessors code1130.graph) = adj1130 := by
  rw [← predecessorsFrom_eq, verticesChecked1130, beq_iff_eq.mp edgesChecked1130]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1130)

private theorem serial1130 : serialCode code1130 = [19, 288, 306, 560, 564] := Eq.refl [19, 288, 306, 560, 564]

private theorem decoded1130 : decodeKey 4 [19, 288, 306, 560, 564] = some code1130 := by
  rw [← serial1130]
  exact decodeKey_serial code1130 (by decide) (by decide +kernel)

private def code1131 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 1, 3].get⟩

private def adj1131 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 10], [8, 9, 12], [2, 3], [2, 8], [5, 7], [4, 5], [4, 11], [10, 12], [5, 11]]

private def witness1131 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 3)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 3)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (3, 1), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 3), (7, 3), (4, 3), (6, 3), (3, 2), (1, 1), (5, 3), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1131 : Vector Nat 13 := #v[0, 66, 215, 120, 153, 69, 162, 60, 43, 42, 55, 24, 23]

private theorem bfs1131 : bfsCheck 13 (adjData adj1131) (witnessData witness1131) = true := Eq.refl true

private theorem scores1131 : scoresCheck 13 6 (witnessData witness1131) scaled1131.toList = true := Eq.refl true

private theorem margin1131 : marginCheck 13 (adjData adj1131) scaled1131.toList = true := Eq.refl true

private def vertices1131 : Vector code1131.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1131.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1131.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1131.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1131.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1131.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1131.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1131.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1131.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1131.extra 4))⟩]

private def edges1131 : List (code1131.Vertex × code1131.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1131.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1131.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1131.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1131.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1131.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1131.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1131.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1131.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1131.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1131.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1131.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1131.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1131.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1131.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1131.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1131.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1131.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1131.extra 4))⟩, Sum.inl 3)]

private theorem increasing1131 : MostafaCompact.increasing (vertices1131.toList.map (vertexKey code1131)) = true := Eq.refl true

private theorem verticesChecked1131 : (letI := codeOrder code1131; vertexVector code1131.Vertex) = vertices1131 :=
  vertexVector_of_increasing code1131 vertices1131 increasing1131

private theorem edgesChecked1131 : ((orderedEdges code1131) == edges1131) = true := Eq.refl true

private theorem adjRaw1131 : ((predecessorsFrom code1131 vertices1131 edges1131).toList == adj1131.toList) = true := Eq.refl true

private theorem adjChecked1131 : (letI := codeOrder code1131; indexedPredecessors code1131.graph) = adj1131 := by
  rw [← predecessorsFrom_eq, verticesChecked1131, beq_iff_eq.mp edgesChecked1131]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1131)

private theorem serial1131 : serialCode code1131 = [19, 288, 306, 561, 563] := Eq.refl [19, 288, 306, 561, 563]

private theorem decoded1131 : decodeKey 4 [19, 288, 306, 561, 563] = some code1131 := by
  rw [← serial1131]
  exact decodeKey_serial code1131 (by decide) (by decide +kernel)

private def code1132 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 2, 2].get⟩

private def adj1132 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 11], [8, 10, 12], [2, 3], [2, 8], [5, 7], [4, 10], [5, 9], [4, 12], [5, 11]]

private def witness1132 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1132 : Vector Nat 13 := #v[0, 22, 72, 40, 48, 16, 54, 22, 16, 14, 6, 14, 6]

private theorem bfs1132 : bfsCheck 13 (adjData adj1132) (witnessData witness1132) = true := Eq.refl true

private theorem scores1132 : scoresCheck 13 2 (witnessData witness1132) scaled1132.toList = true := Eq.refl true

private theorem margin1132 : marginCheck 13 (adjData adj1132) scaled1132.toList = true := Eq.refl true

private def vertices1132 : Vector code1132.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1132.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1132.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1132.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1132.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1132.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1132.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1132.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1132.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1132.extra 4))⟩]

private def edges1132 : List (code1132.Vertex × code1132.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1132.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1132.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1132.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1132.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1132.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1132.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1132.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1132.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1132.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1132.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1132.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1132.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1132.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1132.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1132.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1132.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1132.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1132.extra 4))⟩, Sum.inl 3)]

private theorem increasing1132 : MostafaCompact.increasing (vertices1132.toList.map (vertexKey code1132)) = true := Eq.refl true

private theorem verticesChecked1132 : (letI := codeOrder code1132; vertexVector code1132.Vertex) = vertices1132 :=
  vertexVector_of_increasing code1132 vertices1132 increasing1132

private theorem edgesChecked1132 : ((orderedEdges code1132) == edges1132) = true := Eq.refl true

private theorem adjRaw1132 : ((predecessorsFrom code1132 vertices1132 edges1132).toList == adj1132.toList) = true := Eq.refl true

private theorem adjChecked1132 : (letI := codeOrder code1132; indexedPredecessors code1132.graph) = adj1132 := by
  rw [← predecessorsFrom_eq, verticesChecked1132, beq_iff_eq.mp edgesChecked1132]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1132)

private theorem serial1132 : serialCode code1132 = [19, 288, 306, 562, 562] := Eq.refl [19, 288, 306, 562, 562]

private theorem decoded1132 : decodeKey 4 [19, 288, 306, 562, 562] = some code1132 := by
  rw [← serial1132]
  exact decodeKey_serial code1132 (by decide) (by decide +kernel)

private def code1133 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 0, 3].get⟩

private def adj1133 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 10], [4, 9, 12], [2, 3], [2, 8], [7, 9], [5, 8], [4, 11], [10, 12], [5, 11]]

private def witness1133 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1133 : Vector Nat 13 := #v[0, 22, 74, 40, 57, 33, 54, 17, 9, 10, 14, 2, 6]

private theorem bfs1133 : bfsCheck 13 (adjData adj1133) (witnessData witness1133) = true := Eq.refl true

private theorem scores1133 : scoresCheck 13 2 (witnessData witness1133) scaled1133.toList = true := Eq.refl true

private theorem margin1133 : marginCheck 13 (adjData adj1133) scaled1133.toList = true := Eq.refl true

private def vertices1133 : Vector code1133.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1133.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1133.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1133.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1133.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1133.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1133.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1133.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1133.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1133.extra 4))⟩]

private def edges1133 : List (code1133.Vertex × code1133.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1133.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1133.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1133.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1133.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1133.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1133.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1133.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1133.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1133.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1133.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1133.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1133.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1133.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1133.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1133.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1133.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1133.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1133.extra 4))⟩, Sum.inl 3)]

private theorem increasing1133 : MostafaCompact.increasing (vertices1133.toList.map (vertexKey code1133)) = true := Eq.refl true

private theorem verticesChecked1133 : (letI := codeOrder code1133; vertexVector code1133.Vertex) = vertices1133 :=
  vertexVector_of_increasing code1133 vertices1133 increasing1133

private theorem edgesChecked1133 : ((orderedEdges code1133) == edges1133) = true := Eq.refl true

private theorem adjRaw1133 : ((predecessorsFrom code1133 vertices1133 edges1133).toList == adj1133.toList) = true := Eq.refl true

private theorem adjChecked1133 : (letI := codeOrder code1133; indexedPredecessors code1133.graph) = adj1133 := by
  rw [← predecessorsFrom_eq, verticesChecked1133, beq_iff_eq.mp edgesChecked1133]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1133)

private theorem serial1133 : serialCode code1133 = [19, 288, 307, 560, 563] := Eq.refl [19, 288, 307, 560, 563]

private theorem decoded1133 : decodeKey 4 [19, 288, 307, 560, 563] = some code1133 := by
  rw [← serial1133]
  exact decodeKey_serial code1133 (by decide) (by decide +kernel)

private def code1134 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 1, 2].get⟩

private def adj1134 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 10, 11], [9, 10, 12], [2, 3], [2, 8], [7, 9], [5, 8], [4, 5], [4, 12], [5, 11]]

private def witness1134 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (6, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1134 : Vector Nat 13 := #v[0, 22, 74, 40, 48, 16, 54, 23, 15, 10, 14, 13, 5]

private theorem bfs1134 : bfsCheck 13 (adjData adj1134) (witnessData witness1134) = true := Eq.refl true

private theorem scores1134 : scoresCheck 13 2 (witnessData witness1134) scaled1134.toList = true := Eq.refl true

private theorem margin1134 : marginCheck 13 (adjData adj1134) scaled1134.toList = true := Eq.refl true

private def vertices1134 : Vector code1134.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1134.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1134.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1134.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1134.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1134.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1134.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1134.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1134.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1134.extra 4))⟩]

private def edges1134 : List (code1134.Vertex × code1134.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1134.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1134.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1134.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1134.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1134.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1134.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1134.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1134.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1134.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1134.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1134.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1134.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1134.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1134.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1134.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1134.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1134.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1134.extra 4))⟩, Sum.inl 3)]

private theorem increasing1134 : MostafaCompact.increasing (vertices1134.toList.map (vertexKey code1134)) = true := Eq.refl true

private theorem verticesChecked1134 : (letI := codeOrder code1134; vertexVector code1134.Vertex) = vertices1134 :=
  vertexVector_of_increasing code1134 vertices1134 increasing1134

private theorem edgesChecked1134 : ((orderedEdges code1134) == edges1134) = true := Eq.refl true

private theorem adjRaw1134 : ((predecessorsFrom code1134 vertices1134 edges1134).toList == adj1134.toList) = true := Eq.refl true

private theorem adjChecked1134 : (letI := codeOrder code1134; indexedPredecessors code1134.graph) = adj1134 := by
  rw [← predecessorsFrom_eq, verticesChecked1134, beq_iff_eq.mp edgesChecked1134]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1134)

private theorem serial1134 : serialCode code1134 = [19, 288, 307, 561, 562] := Eq.refl [19, 288, 307, 561, 562]

private theorem decoded1134 : decodeKey 4 [19, 288, 307, 561, 562] = some code1134 := by
  rw [← serial1134]
  exact decodeKey_serial code1134 (by decide) (by decide +kernel)

private def code1135 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 4, 0, 2].get⟩

private def adj1135 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 11], [4, 10, 12], [2, 3], [2, 8], [7, 9], [8, 10], [5, 9], [4, 12], [5, 11]]

private def witness1135 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 2), (3, 1), (3, 1), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (1, 1), (4, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1135 : Vector Nat 13 := #v[0, 22, 76, 40, 51, 31, 54, 24, 14, 8, 12, 7, 3]

private theorem bfs1135 : bfsCheck 13 (adjData adj1135) (witnessData witness1135) = true := Eq.refl true

private theorem scores1135 : scoresCheck 13 2 (witnessData witness1135) scaled1135.toList = true := Eq.refl true

private theorem margin1135 : marginCheck 13 (adjData adj1135) scaled1135.toList = true := Eq.refl true

private def vertices1135 : Vector code1135.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1135.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1135.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1135.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1135.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1135.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1135.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1135.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1135.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1135.extra 4))⟩]

private def edges1135 : List (code1135.Vertex × code1135.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1135.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1135.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1135.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1135.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1135.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1135.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1135.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1135.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1135.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1135.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1135.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1135.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1135.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1135.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1135.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1135.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1135.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1135.extra 4))⟩, Sum.inl 3)]

private theorem increasing1135 : MostafaCompact.increasing (vertices1135.toList.map (vertexKey code1135)) = true := Eq.refl true

private theorem verticesChecked1135 : (letI := codeOrder code1135; vertexVector code1135.Vertex) = vertices1135 :=
  vertexVector_of_increasing code1135 vertices1135 increasing1135

private theorem edgesChecked1135 : ((orderedEdges code1135) == edges1135) = true := Eq.refl true

private theorem adjRaw1135 : ((predecessorsFrom code1135 vertices1135 edges1135).toList == adj1135.toList) = true := Eq.refl true

private theorem adjChecked1135 : (letI := codeOrder code1135; indexedPredecessors code1135.graph) = adj1135 := by
  rw [← predecessorsFrom_eq, verticesChecked1135, beq_iff_eq.mp edgesChecked1135]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1135)

private theorem serial1135 : serialCode code1135 = [19, 288, 308, 560, 562] := Eq.refl [19, 288, 308, 560, 562]

private theorem decoded1135 : decodeKey 4 [19, 288, 308, 560, 562] = some code1135 := by
  rw [← serial1135]
  exact decodeKey_serial code1135 (by decide) (by decide +kernel)

private def code1136 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 4, 1, 1].get⟩

private def adj1136 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 11, 12], [10, 11, 12], [2, 3], [2, 8], [7, 9], [8, 10], [5, 9], [4, 5], [4, 5]]

private def witness1136 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 3), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 3), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 3), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (2, 1), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (0, 1), (4, 2), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 3), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(8, 3), (7, 3), (4, 3), (6, 3), (3, 2), (1, 1), (5, 3), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1136 : Vector Nat 13 := #v[0, 66, 228, 120, 135, 63, 162, 84, 56, 36, 36, 35, 35]

private theorem bfs1136 : bfsCheck 13 (adjData adj1136) (witnessData witness1136) = true := Eq.refl true

private theorem scores1136 : scoresCheck 13 6 (witnessData witness1136) scaled1136.toList = true := Eq.refl true

private theorem margin1136 : marginCheck 13 (adjData adj1136) scaled1136.toList = true := Eq.refl true

private def vertices1136 : Vector code1136.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1136.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1136.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1136.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1136.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1136.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1136.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1136.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1136.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1136.extra 4))⟩]

private def edges1136 : List (code1136.Vertex × code1136.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1136.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1136.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1136.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1136.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1136.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1136.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1136.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1136.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1136.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1136.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1136.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1136.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1136.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1136.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1136.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1136.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1136.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1136.extra 4))⟩, Sum.inl 3)]

private theorem increasing1136 : MostafaCompact.increasing (vertices1136.toList.map (vertexKey code1136)) = true := Eq.refl true

private theorem verticesChecked1136 : (letI := codeOrder code1136; vertexVector code1136.Vertex) = vertices1136 :=
  vertexVector_of_increasing code1136 vertices1136 increasing1136

private theorem edgesChecked1136 : ((orderedEdges code1136) == edges1136) = true := Eq.refl true

private theorem adjRaw1136 : ((predecessorsFrom code1136 vertices1136 edges1136).toList == adj1136.toList) = true := Eq.refl true

private theorem adjChecked1136 : (letI := codeOrder code1136; indexedPredecessors code1136.graph) = adj1136 := by
  rw [← predecessorsFrom_eq, verticesChecked1136, beq_iff_eq.mp edgesChecked1136]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1136)

private theorem serial1136 : serialCode code1136 = [19, 288, 308, 561, 561] := Eq.refl [19, 288, 308, 561, 561]

private theorem decoded1136 : decodeKey 4 [19, 288, 308, 561, 561] = some code1136 := by
  rw [← serial1136]
  exact decodeKey_serial code1136 (by decide) (by decide +kernel)

private def code1137 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 0, 4].get⟩

private def adj1137 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 8, 12], [2, 3], [2, 6], [4, 10], [9, 11], [10, 12], [6, 11]]

private def witness1137 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (3, 2), (5, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 2), (4, 2), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1137 : Vector Nat 13 := #v[0, 22, 66, 40, 37, 30, 37, 54, 30, 18, 5, 5, 18]

private theorem bfs1137 : bfsCheck 13 (adjData adj1137) (witnessData witness1137) = true := Eq.refl true

private theorem scores1137 : scoresCheck 13 2 (witnessData witness1137) scaled1137.toList = true := Eq.refl true

private theorem margin1137 : marginCheck 13 (adjData adj1137) scaled1137.toList = true := Eq.refl true

private def vertices1137 : Vector code1137.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1137.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1137.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1137.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1137.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1137.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1137.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1137.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1137.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1137.extra 4))⟩]

private def edges1137 : List (code1137.Vertex × code1137.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1137.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1137.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1137.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1137.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1137.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1137.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1137.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1137.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1137.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1137.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1137.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1137.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1137.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1137.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1137.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1137.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1137.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1137.extra 4))⟩, Sum.inl 3)]

private theorem increasing1137 : MostafaCompact.increasing (vertices1137.toList.map (vertexKey code1137)) = true := Eq.refl true

private theorem verticesChecked1137 : (letI := codeOrder code1137; vertexVector code1137.Vertex) = vertices1137 :=
  vertexVector_of_increasing code1137 vertices1137 increasing1137

private theorem edgesChecked1137 : ((orderedEdges code1137) == edges1137) = true := Eq.refl true

private theorem adjRaw1137 : ((predecessorsFrom code1137 vertices1137 edges1137).toList == adj1137.toList) = true := Eq.refl true

private theorem adjChecked1137 : (letI := codeOrder code1137; indexedPredecessors code1137.graph) = adj1137 := by
  rw [← predecessorsFrom_eq, verticesChecked1137, beq_iff_eq.mp edgesChecked1137]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1137)

private theorem serial1137 : serialCode code1137 = [19, 289, 305, 560, 564] := Eq.refl [19, 289, 305, 560, 564]

private theorem decoded1137 : decodeKey 4 [19, 289, 305, 560, 564] = some code1137 := by
  rw [← serial1137]
  exact decodeKey_serial code1137 (by decide) (by decide +kernel)

private def code1138 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 1, 3].get⟩

private def adj1138 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 10], [2, 4], [8, 9, 12], [2, 3], [2, 6], [4, 6], [4, 11], [10, 12], [6, 11]]

private def witness1138 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 2), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (0, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (3, 2), (4, 1), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (2, 1), (5, 2), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (4, 3), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1138 : Vector Nat 13 := #v[0, 66, 208, 120, 101, 95, 101, 162, 95, 22, 35, 16, 35]

private theorem bfs1138 : bfsCheck 13 (adjData adj1138) (witnessData witness1138) = true := Eq.refl true

private theorem scores1138 : scoresCheck 13 6 (witnessData witness1138) scaled1138.toList = true := Eq.refl true

private theorem margin1138 : marginCheck 13 (adjData adj1138) scaled1138.toList = true := Eq.refl true

private def vertices1138 : Vector code1138.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1138.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1138.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1138.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1138.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1138.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1138.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1138.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1138.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1138.extra 4))⟩]

private def edges1138 : List (code1138.Vertex × code1138.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1138.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1138.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1138.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1138.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1138.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1138.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1138.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1138.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1138.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1138.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1138.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1138.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1138.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1138.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1138.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1138.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1138.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1138.extra 4))⟩, Sum.inl 3)]

private theorem increasing1138 : MostafaCompact.increasing (vertices1138.toList.map (vertexKey code1138)) = true := Eq.refl true

private theorem verticesChecked1138 : (letI := codeOrder code1138; vertexVector code1138.Vertex) = vertices1138 :=
  vertexVector_of_increasing code1138 vertices1138 increasing1138

private theorem edgesChecked1138 : ((orderedEdges code1138) == edges1138) = true := Eq.refl true

private theorem adjRaw1138 : ((predecessorsFrom code1138 vertices1138 edges1138).toList == adj1138.toList) = true := Eq.refl true

private theorem adjChecked1138 : (letI := codeOrder code1138; indexedPredecessors code1138.graph) = adj1138 := by
  rw [← predecessorsFrom_eq, verticesChecked1138, beq_iff_eq.mp edgesChecked1138]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1138)

private theorem serial1138 : serialCode code1138 = [19, 289, 305, 561, 563] := Eq.refl [19, 289, 305, 561, 563]

private theorem decoded1138 : decodeKey 4 [19, 289, 305, 561, 563] = some code1138 := by
  rw [← serial1138]
  exact decodeKey_serial code1138 (by decide) (by decide +kernel)

private def code1139 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 2, 2].get⟩

private def adj1139 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 11], [2, 4], [8, 10, 12], [2, 3], [2, 6], [4, 10], [6, 9], [4, 12], [6, 11]]

private def witness1139 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (7, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (6, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1139 : Vector Nat 13 := #v[0, 22, 70, 40, 32, 32, 32, 54, 32, 6, 6, 6, 6]

private theorem bfs1139 : bfsCheck 13 (adjData adj1139) (witnessData witness1139) = true := Eq.refl true

private theorem scores1139 : scoresCheck 13 2 (witnessData witness1139) scaled1139.toList = true := Eq.refl true

private theorem margin1139 : marginCheck 13 (adjData adj1139) scaled1139.toList = true := Eq.refl true

private def vertices1139 : Vector code1139.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1139.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1139.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1139.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1139.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1139.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1139.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1139.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1139.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1139.extra 4))⟩]

private def edges1139 : List (code1139.Vertex × code1139.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1139.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1139.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1139.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1139.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1139.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1139.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1139.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1139.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1139.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1139.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1139.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1139.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1139.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1139.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1139.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1139.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1139.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1139.extra 4))⟩, Sum.inl 3)]

private theorem increasing1139 : MostafaCompact.increasing (vertices1139.toList.map (vertexKey code1139)) = true := Eq.refl true

private theorem verticesChecked1139 : (letI := codeOrder code1139; vertexVector code1139.Vertex) = vertices1139 :=
  vertexVector_of_increasing code1139 vertices1139 increasing1139

private theorem edgesChecked1139 : ((orderedEdges code1139) == edges1139) = true := Eq.refl true

private theorem adjRaw1139 : ((predecessorsFrom code1139 vertices1139 edges1139).toList == adj1139.toList) = true := Eq.refl true

private theorem adjChecked1139 : (letI := codeOrder code1139; indexedPredecessors code1139.graph) = adj1139 := by
  rw [← predecessorsFrom_eq, verticesChecked1139, beq_iff_eq.mp edgesChecked1139]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1139)

private theorem serial1139 : serialCode code1139 = [19, 289, 305, 562, 562] := Eq.refl [19, 289, 305, 562, 562]

private theorem decoded1139 : decodeKey 4 [19, 289, 305, 562, 562] = some code1139 := by
  rw [← serial1139]
  exact decodeKey_serial code1139 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1128).take 12 = [[19, 288, 305, 561, 564], [19, 288, 305, 562, 563], [19, 288, 306, 560, 564], [19, 288, 306, 561, 563], [19, 288, 306, 562, 562], [19, 288, 307, 560, 563], [19, 288, 307, 561, 562], [19, 288, 308, 560, 562], [19, 288, 308, 561, 561], [19, 289, 305, 560, 564], [19, 289, 305, 561, 563], [19, 289, 305, 562, 562]] :=
  Eq.refl [[19, 288, 305, 561, 564], [19, 288, 305, 562, 563], [19, 288, 306, 560, 564], [19, 288, 306, 561, 563], [19, 288, 306, 562, 562], [19, 288, 307, 560, 563], [19, 288, 307, 561, 562], [19, 288, 308, 560, 562], [19, 288, 308, 561, 561], [19, 289, 305, 560, 564], [19, 289, 305, 561, 563], [19, 289, 305, 562, 562]]

theorem slice1128 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1128 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1128 (MostafaFinal.strict_of_compact code1128 adj1128 witness1128
    scaled1128 2 adjChecked1128.symm bfs1128 scores1128 margin1128)
  (scoresOn_cons decoded1129 (MostafaFinal.strict_of_compact code1129 adj1129 witness1129
    scaled1129 2 adjChecked1129.symm bfs1129 scores1129 margin1129)
  (scoresOn_cons decoded1130 (MostafaFinal.strict_of_compact code1130 adj1130 witness1130
    scaled1130 2 adjChecked1130.symm bfs1130 scores1130 margin1130)
  (scoresOn_cons decoded1131 (MostafaFinal.strict_of_compact code1131 adj1131 witness1131
    scaled1131 6 adjChecked1131.symm bfs1131 scores1131 margin1131)
  (scoresOn_cons decoded1132 (MostafaFinal.strict_of_compact code1132 adj1132 witness1132
    scaled1132 2 adjChecked1132.symm bfs1132 scores1132 margin1132)
  (scoresOn_cons decoded1133 (MostafaFinal.strict_of_compact code1133 adj1133 witness1133
    scaled1133 2 adjChecked1133.symm bfs1133 scores1133 margin1133)
  (scoresOn_cons decoded1134 (MostafaFinal.strict_of_compact code1134 adj1134 witness1134
    scaled1134 2 adjChecked1134.symm bfs1134 scores1134 margin1134)
  (scoresOn_cons decoded1135 (MostafaFinal.strict_of_compact code1135 adj1135 witness1135
    scaled1135 2 adjChecked1135.symm bfs1135 scores1135 margin1135)
  (scoresOn_cons decoded1136 (MostafaFinal.strict_of_compact code1136 adj1136 witness1136
    scaled1136 6 adjChecked1136.symm bfs1136 scores1136 margin1136)
  (scoresOn_cons decoded1137 (MostafaFinal.strict_of_compact code1137 adj1137 witness1137
    scaled1137 2 adjChecked1137.symm bfs1137 scores1137 margin1137)
  (scoresOn_cons decoded1138 (MostafaFinal.strict_of_compact code1138 adj1138 witness1138
    scaled1138 6 adjChecked1138.symm bfs1138 scores1138 margin1138)
  (scoresOn_cons decoded1139 (MostafaFinal.strict_of_compact code1139 adj1139 witness1139
    scaled1139 2 adjChecked1139.symm bfs1139 scores1139 margin1139)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1128N12Extra
