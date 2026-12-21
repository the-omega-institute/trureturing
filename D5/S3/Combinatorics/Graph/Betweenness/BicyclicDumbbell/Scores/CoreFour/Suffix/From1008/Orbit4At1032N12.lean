/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1032N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1032 through 1043. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1032N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1032 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 1, 4].get⟩

private def adj1032 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [7, 8, 12], [2, 3], [1, 7], [4, 6], [2, 4], [2, 10], [9, 11], [10, 12], [4, 11]]

private def witness1032 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1032 : Vector Nat 13 := #v[0, 33, 43, 23, 43, 28, 23, 28, 19, 18, 10, 10, 18]

private theorem bfs1032 : bfsCheck 13 (adjData adj1032) (witnessData witness1032) = true := Eq.refl true

private theorem scores1032 : scoresCheck 13 2 (witnessData witness1032) scaled1032.toList = true := Eq.refl true

private theorem margin1032 : marginCheck 13 (adjData adj1032) scaled1032.toList = true := Eq.refl true

private def vertices1032 : Vector code1032.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1032.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1032.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1032.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1032.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1032.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1032.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1032.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1032.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1032.extra 4))⟩]

private def edges1032 : List (code1032.Vertex × code1032.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1032.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1032.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1032.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1032.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1032.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1032.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1032.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1032.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1032.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1032.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1032.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1032.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1032.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1032.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1032.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1032.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1032.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1032.extra 4))⟩, Sum.inl 3)]

private theorem increasing1032 : MostafaCompact.increasing (vertices1032.toList.map (vertexKey code1032)) = true := Eq.refl true

private theorem verticesChecked1032 : (letI := codeOrder code1032; vertexVector code1032.Vertex) = vertices1032 :=
  vertexVector_of_increasing code1032 vertices1032 increasing1032

private theorem edgesChecked1032 : ((orderedEdges code1032) == edges1032) = true := Eq.refl true

private theorem adjRaw1032 : ((predecessorsFrom code1032 vertices1032 edges1032).toList == adj1032.toList) = true := Eq.refl true

private theorem adjChecked1032 : (letI := codeOrder code1032; indexedPredecessors code1032.graph) = adj1032 := by
  rw [← predecessorsFrom_eq, verticesChecked1032, beq_iff_eq.mp edgesChecked1032]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1032)

private theorem serial1032 : serialCode code1032 = [16, 290, 306, 561, 564] := Eq.refl [16, 290, 306, 561, 564]

private theorem decoded1032 : decodeKey 4 [16, 290, 306, 561, 564] = some code1032 := by
  rw [← serial1032]
  exact decodeKey_serial code1032 (by decide) (by decide +kernel)

private def code1033 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 2, 3].get⟩

private def adj1033 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 8, 10], [1, 5], [7, 9, 12], [2, 3], [1, 7], [4, 6], [2, 9], [4, 8], [2, 11], [10, 12], [4, 11]]

private def witness1033 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1033 : Vector Nat 13 := #v[0, 36, 38, 25, 38, 28, 25, 28, 14, 14, 15, 12, 15]

private theorem bfs1033 : bfsCheck 13 (adjData adj1033) (witnessData witness1033) = true := Eq.refl true

private theorem scores1033 : scoresCheck 13 2 (witnessData witness1033) scaled1033.toList = true := Eq.refl true

private theorem margin1033 : marginCheck 13 (adjData adj1033) scaled1033.toList = true := Eq.refl true

private def vertices1033 : Vector code1033.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1033.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1033.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1033.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1033.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1033.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1033.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1033.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1033.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1033.extra 4))⟩]

private def edges1033 : List (code1033.Vertex × code1033.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1033.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1033.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1033.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1033.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1033.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1033.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1033.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1033.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1033.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1033.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1033.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1033.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1033.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1033.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1033.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1033.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1033.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1033.extra 4))⟩, Sum.inl 3)]

private theorem increasing1033 : MostafaCompact.increasing (vertices1033.toList.map (vertexKey code1033)) = true := Eq.refl true

private theorem verticesChecked1033 : (letI := codeOrder code1033; vertexVector code1033.Vertex) = vertices1033 :=
  vertexVector_of_increasing code1033 vertices1033 increasing1033

private theorem edgesChecked1033 : ((orderedEdges code1033) == edges1033) = true := Eq.refl true

private theorem adjRaw1033 : ((predecessorsFrom code1033 vertices1033 edges1033).toList == adj1033.toList) = true := Eq.refl true

private theorem adjChecked1033 : (letI := codeOrder code1033; indexedPredecessors code1033.graph) = adj1033 := by
  rw [← predecessorsFrom_eq, verticesChecked1033, beq_iff_eq.mp edgesChecked1033]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1033)

private theorem serial1033 : serialCode code1033 = [16, 290, 306, 562, 563] := Eq.refl [16, 290, 306, 562, 563]

private theorem decoded1033 : decodeKey 4 [16, 290, 306, 562, 563] = some code1033 := by
  rw [← serial1033]
  exact decodeKey_serial code1033 (by decide) (by decide +kernel)

private def code1034 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 0, 4].get⟩

private def adj1034 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 8, 12], [2, 3], [1, 7], [6, 8], [4, 7], [2, 10], [9, 11], [10, 12], [4, 11]]

private def witness1034 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (6, 3), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 3), (6, 3), (3, 2), (5, 2), (2, 1), (4, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1034 : Vector Nat 13 := #v[0, 98, 156, 85, 144, 103, 52, 65, 83, 56, 22, 20, 52]

private theorem bfs1034 : bfsCheck 13 (adjData adj1034) (witnessData witness1034) = true := Eq.refl true

private theorem scores1034 : scoresCheck 13 6 (witnessData witness1034) scaled1034.toList = true := Eq.refl true

private theorem margin1034 : marginCheck 13 (adjData adj1034) scaled1034.toList = true := Eq.refl true

private def vertices1034 : Vector code1034.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1034.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1034.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1034.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1034.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1034.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1034.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1034.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1034.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1034.extra 4))⟩]

private def edges1034 : List (code1034.Vertex × code1034.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1034.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1034.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1034.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1034.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1034.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1034.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1034.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1034.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1034.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1034.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1034.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1034.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1034.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1034.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1034.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1034.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1034.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1034.extra 4))⟩, Sum.inl 3)]

private theorem increasing1034 : MostafaCompact.increasing (vertices1034.toList.map (vertexKey code1034)) = true := Eq.refl true

private theorem verticesChecked1034 : (letI := codeOrder code1034; vertexVector code1034.Vertex) = vertices1034 :=
  vertexVector_of_increasing code1034 vertices1034 increasing1034

private theorem edgesChecked1034 : ((orderedEdges code1034) == edges1034) = true := Eq.refl true

private theorem adjRaw1034 : ((predecessorsFrom code1034 vertices1034 edges1034).toList == adj1034.toList) = true := Eq.refl true

private theorem adjChecked1034 : (letI := codeOrder code1034; indexedPredecessors code1034.graph) = adj1034 := by
  rw [← predecessorsFrom_eq, verticesChecked1034, beq_iff_eq.mp edgesChecked1034]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1034)

private theorem serial1034 : serialCode code1034 = [16, 290, 307, 560, 564] := Eq.refl [16, 290, 307, 560, 564]

private theorem decoded1034 : decodeKey 4 [16, 290, 307, 560, 564] = some code1034 := by
  rw [← serial1034]
  exact decodeKey_serial code1034 (by decide) (by decide +kernel)

private def code1035 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 1, 3].get⟩

private def adj1035 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 9, 10], [1, 5], [8, 9, 12], [2, 3], [1, 7], [6, 8], [4, 7], [2, 4], [2, 11], [10, 12], [4, 11]]

private def witness1035 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 1), (5, 2), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 2), (5, 2), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1035 : Vector Nat 13 := #v[0, 36, 42, 28, 38, 32, 22, 24, 28, 18, 14, 8, 12]

private theorem bfs1035 : bfsCheck 13 (adjData adj1035) (witnessData witness1035) = true := Eq.refl true

private theorem scores1035 : scoresCheck 13 2 (witnessData witness1035) scaled1035.toList = true := Eq.refl true

private theorem margin1035 : marginCheck 13 (adjData adj1035) scaled1035.toList = true := Eq.refl true

private def vertices1035 : Vector code1035.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1035.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1035.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1035.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1035.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1035.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1035.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1035.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1035.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1035.extra 4))⟩]

private def edges1035 : List (code1035.Vertex × code1035.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1035.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1035.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1035.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1035.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1035.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1035.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1035.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1035.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1035.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1035.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1035.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1035.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1035.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1035.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1035.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1035.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1035.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1035.extra 4))⟩, Sum.inl 3)]

private theorem increasing1035 : MostafaCompact.increasing (vertices1035.toList.map (vertexKey code1035)) = true := Eq.refl true

private theorem verticesChecked1035 : (letI := codeOrder code1035; vertexVector code1035.Vertex) = vertices1035 :=
  vertexVector_of_increasing code1035 vertices1035 increasing1035

private theorem edgesChecked1035 : ((orderedEdges code1035) == edges1035) = true := Eq.refl true

private theorem adjRaw1035 : ((predecessorsFrom code1035 vertices1035 edges1035).toList == adj1035.toList) = true := Eq.refl true

private theorem adjChecked1035 : (letI := codeOrder code1035; indexedPredecessors code1035.graph) = adj1035 := by
  rw [← predecessorsFrom_eq, verticesChecked1035, beq_iff_eq.mp edgesChecked1035]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1035)

private theorem serial1035 : serialCode code1035 = [16, 290, 307, 561, 563] := Eq.refl [16, 290, 307, 561, 563]

private theorem decoded1035 : decodeKey 4 [16, 290, 307, 561, 563] = some code1035 := by
  rw [← serial1035]
  exact decodeKey_serial code1035 (by decide) (by decide +kernel)

private def code1036 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 2, 2].get⟩

private def adj1036 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 9, 11], [1, 5], [8, 10, 12], [2, 3], [1, 7], [6, 8], [4, 7], [2, 10], [4, 9], [2, 12], [4, 11]]

private def witness1036 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 1), (5, 3), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 3), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 2), (5, 3), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (0, 1), (3, 1), (4, 1), (5, 3), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (5, 3), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (1, 1), (5, 3), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1036 : Vector Nat 13 := #v[0, 114, 116, 88, 104, 96, 72, 76, 84, 42, 39, 42, 39]

private theorem bfs1036 : bfsCheck 13 (adjData adj1036) (witnessData witness1036) = true := Eq.refl true

private theorem scores1036 : scoresCheck 13 6 (witnessData witness1036) scaled1036.toList = true := Eq.refl true

private theorem margin1036 : marginCheck 13 (adjData adj1036) scaled1036.toList = true := Eq.refl true

private def vertices1036 : Vector code1036.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1036.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1036.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1036.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1036.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1036.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1036.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1036.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1036.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1036.extra 4))⟩]

private def edges1036 : List (code1036.Vertex × code1036.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1036.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1036.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1036.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1036.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1036.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1036.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1036.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1036.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1036.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1036.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1036.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1036.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1036.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1036.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1036.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1036.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1036.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1036.extra 4))⟩, Sum.inl 3)]

private theorem increasing1036 : MostafaCompact.increasing (vertices1036.toList.map (vertexKey code1036)) = true := Eq.refl true

private theorem verticesChecked1036 : (letI := codeOrder code1036; vertexVector code1036.Vertex) = vertices1036 :=
  vertexVector_of_increasing code1036 vertices1036 increasing1036

private theorem edgesChecked1036 : ((orderedEdges code1036) == edges1036) = true := Eq.refl true

private theorem adjRaw1036 : ((predecessorsFrom code1036 vertices1036 edges1036).toList == adj1036.toList) = true := Eq.refl true

private theorem adjChecked1036 : (letI := codeOrder code1036; indexedPredecessors code1036.graph) = adj1036 := by
  rw [← predecessorsFrom_eq, verticesChecked1036, beq_iff_eq.mp edgesChecked1036]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1036)

private theorem serial1036 : serialCode code1036 = [16, 290, 307, 562, 562] := Eq.refl [16, 290, 307, 562, 562]

private theorem decoded1036 : decodeKey 4 [16, 290, 307, 562, 562] = some code1036 := by
  rw [← serial1036]
  exact decodeKey_serial code1036 (by decide) (by decide +kernel)

private def code1037 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 0, 3].get⟩

private def adj1037 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [4, 5, 10], [1, 5], [2, 9, 12], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 11], [10, 12], [4, 11]]

private def witness1037 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1037 : Vector Nat 13 := #v[0, 37, 49, 33, 43, 37, 18, 19, 23, 27, 11, 2, 9]

private theorem bfs1037 : bfsCheck 13 (adjData adj1037) (witnessData witness1037) = true := Eq.refl true

private theorem scores1037 : scoresCheck 13 2 (witnessData witness1037) scaled1037.toList = true := Eq.refl true

private theorem margin1037 : marginCheck 13 (adjData adj1037) scaled1037.toList = true := Eq.refl true

private def vertices1037 : Vector code1037.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1037.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1037.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1037.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1037.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1037.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1037.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1037.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1037.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1037.extra 4))⟩]

private def edges1037 : List (code1037.Vertex × code1037.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1037.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1037.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1037.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1037.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1037.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1037.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1037.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1037.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1037.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1037.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1037.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1037.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1037.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1037.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1037.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1037.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1037.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1037.extra 4))⟩, Sum.inl 3)]

private theorem increasing1037 : MostafaCompact.increasing (vertices1037.toList.map (vertexKey code1037)) = true := Eq.refl true

private theorem verticesChecked1037 : (letI := codeOrder code1037; vertexVector code1037.Vertex) = vertices1037 :=
  vertexVector_of_increasing code1037 vertices1037 increasing1037

private theorem edgesChecked1037 : ((orderedEdges code1037) == edges1037) = true := Eq.refl true

private theorem adjRaw1037 : ((predecessorsFrom code1037 vertices1037 edges1037).toList == adj1037.toList) = true := Eq.refl true

private theorem adjChecked1037 : (letI := codeOrder code1037; indexedPredecessors code1037.graph) = adj1037 := by
  rw [← predecessorsFrom_eq, verticesChecked1037, beq_iff_eq.mp edgesChecked1037]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1037)

private theorem serial1037 : serialCode code1037 = [16, 290, 308, 560, 563] := Eq.refl [16, 290, 308, 560, 563]

private theorem decoded1037 : decodeKey 4 [16, 290, 308, 560, 563] = some code1037 := by
  rw [← serial1037]
  exact decodeKey_serial code1037 (by decide) (by decide +kernel)

private def code1038 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 1, 2].get⟩

private def adj1038 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 10, 11], [1, 5], [9, 10, 12], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 4], [2, 12], [4, 11]]

private def witness1038 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1038 : Vector Nat 13 := #v[0, 40, 39, 33, 32, 35, 23, 23, 25, 27, 17, 10, 8]

private theorem bfs1038 : bfsCheck 13 (adjData adj1038) (witnessData witness1038) = true := Eq.refl true

private theorem scores1038 : scoresCheck 13 2 (witnessData witness1038) scaled1038.toList = true := Eq.refl true

private theorem margin1038 : marginCheck 13 (adjData adj1038) scaled1038.toList = true := Eq.refl true

private def vertices1038 : Vector code1038.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1038.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1038.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1038.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1038.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1038.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1038.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1038.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1038.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1038.extra 4))⟩]

private def edges1038 : List (code1038.Vertex × code1038.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1038.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1038.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1038.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1038.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1038.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1038.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1038.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1038.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1038.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1038.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1038.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1038.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1038.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1038.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1038.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1038.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1038.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1038.extra 4))⟩, Sum.inl 3)]

private theorem increasing1038 : MostafaCompact.increasing (vertices1038.toList.map (vertexKey code1038)) = true := Eq.refl true

private theorem verticesChecked1038 : (letI := codeOrder code1038; vertexVector code1038.Vertex) = vertices1038 :=
  vertexVector_of_increasing code1038 vertices1038 increasing1038

private theorem edgesChecked1038 : ((orderedEdges code1038) == edges1038) = true := Eq.refl true

private theorem adjRaw1038 : ((predecessorsFrom code1038 vertices1038 edges1038).toList == adj1038.toList) = true := Eq.refl true

private theorem adjChecked1038 : (letI := codeOrder code1038; indexedPredecessors code1038.graph) = adj1038 := by
  rw [← predecessorsFrom_eq, verticesChecked1038, beq_iff_eq.mp edgesChecked1038]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1038)

private theorem serial1038 : serialCode code1038 = [16, 290, 308, 561, 562] := Eq.refl [16, 290, 308, 561, 562]

private theorem decoded1038 : decodeKey 4 [16, 290, 308, 561, 562] = some code1038 := by
  rw [← serial1038]
  exact decodeKey_serial code1038 (by decide) (by decide +kernel)

private def code1039 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 5, 0, 2].get⟩

private def adj1039 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [4, 5, 11], [1, 5], [2, 10, 12], [2, 3], [1, 7], [6, 8], [7, 9], [8, 10], [4, 9], [2, 12], [4, 11]]

private def witness1039 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 3), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (6, 3), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1039 : Vector Nat 13 := #v[0, 126, 131, 105, 116, 111, 71, 65, 69, 75, 84, 17, 14]

private theorem bfs1039 : bfsCheck 13 (adjData adj1039) (witnessData witness1039) = true := Eq.refl true

private theorem scores1039 : scoresCheck 13 6 (witnessData witness1039) scaled1039.toList = true := Eq.refl true

private theorem margin1039 : marginCheck 13 (adjData adj1039) scaled1039.toList = true := Eq.refl true

private def vertices1039 : Vector code1039.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1039.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1039.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1039.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1039.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1039.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1039.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1039.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1039.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1039.extra 4))⟩]

private def edges1039 : List (code1039.Vertex × code1039.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1039.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1039.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1039.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1039.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1039.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1039.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1039.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1039.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1039.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1039.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1039.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1039.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1039.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1039.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1039.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1039.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1039.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1039.extra 4))⟩, Sum.inl 3)]

private theorem increasing1039 : MostafaCompact.increasing (vertices1039.toList.map (vertexKey code1039)) = true := Eq.refl true

private theorem verticesChecked1039 : (letI := codeOrder code1039; vertexVector code1039.Vertex) = vertices1039 :=
  vertexVector_of_increasing code1039 vertices1039 increasing1039

private theorem edgesChecked1039 : ((orderedEdges code1039) == edges1039) = true := Eq.refl true

private theorem adjRaw1039 : ((predecessorsFrom code1039 vertices1039 edges1039).toList == adj1039.toList) = true := Eq.refl true

private theorem adjChecked1039 : (letI := codeOrder code1039; indexedPredecessors code1039.graph) = adj1039 := by
  rw [← predecessorsFrom_eq, verticesChecked1039, beq_iff_eq.mp edgesChecked1039]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1039)

private theorem serial1039 : serialCode code1039 = [16, 290, 309, 560, 562] := Eq.refl [16, 290, 309, 560, 562]

private theorem decoded1039 : decodeKey 4 [16, 290, 309, 560, 562] = some code1039 := by
  rw [← serial1039]
  exact decodeKey_serial code1039 (by decide) (by decide +kernel)

private def code1040 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 5, 1, 1].get⟩

private def adj1040 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 10, 12], [1, 5], [10, 11, 12], [2, 3], [1, 7], [6, 8], [7, 9], [8, 11], [2, 4], [4, 9], [2, 4]]

private def witness1040 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (5, 1), (5, 2), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (3, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (5, 1), (5, 2), (2, 1), (4, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 1), (2, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(6, 1), (5, 1), (3, 2), (5, 2), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled1040 : Vector Nat 13 := #v[0, 44, 35, 34, 29, 34, 28, 26, 26, 26, 11, 26, 11]

private theorem bfs1040 : bfsCheck 13 (adjData adj1040) (witnessData witness1040) = true := Eq.refl true

private theorem scores1040 : scoresCheck 13 2 (witnessData witness1040) scaled1040.toList = true := Eq.refl true

private theorem margin1040 : marginCheck 13 (adjData adj1040) scaled1040.toList = true := Eq.refl true

private def vertices1040 : Vector code1040.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1040.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1040.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1040.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1040.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1040.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1040.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1040.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1040.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1040.extra 4))⟩]

private def edges1040 : List (code1040.Vertex × code1040.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1040.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1040.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1040.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1040.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1040.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1040.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1040.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1040.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1040.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1040.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1040.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1040.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1040.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1040.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1040.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1040.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1040.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1040.extra 4))⟩, Sum.inl 3)]

private theorem increasing1040 : MostafaCompact.increasing (vertices1040.toList.map (vertexKey code1040)) = true := Eq.refl true

private theorem verticesChecked1040 : (letI := codeOrder code1040; vertexVector code1040.Vertex) = vertices1040 :=
  vertexVector_of_increasing code1040 vertices1040 increasing1040

private theorem edgesChecked1040 : ((orderedEdges code1040) == edges1040) = true := Eq.refl true

private theorem adjRaw1040 : ((predecessorsFrom code1040 vertices1040 edges1040).toList == adj1040.toList) = true := Eq.refl true

private theorem adjChecked1040 : (letI := codeOrder code1040; indexedPredecessors code1040.graph) = adj1040 := by
  rw [← predecessorsFrom_eq, verticesChecked1040, beq_iff_eq.mp edgesChecked1040]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1040)

private theorem serial1040 : serialCode code1040 = [16, 290, 309, 561, 561] := Eq.refl [16, 290, 309, 561, 561]

private theorem decoded1040 : decodeKey 4 [16, 290, 309, 561, 561] = some code1040 := by
  rw [← serial1040]
  exact decodeKey_serial code1040 (by decide) (by decide +kernel)

private def code1041 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 0, 3].get⟩

private def adj1041 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 7], [4, 6, 10], [1, 5], [2, 9, 12], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 11], [10, 12], [4, 11]]

private def witness1041 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1041 : Vector Nat 13 := #v[0, 34, 44, 24, 44, 28, 32, 24, 28, 32, 10, 2, 10]

private theorem bfs1041 : bfsCheck 13 (adjData adj1041) (witnessData witness1041) = true := Eq.refl true

private theorem scores1041 : scoresCheck 13 2 (witnessData witness1041) scaled1041.toList = true := Eq.refl true

private theorem margin1041 : marginCheck 13 (adjData adj1041) scaled1041.toList = true := Eq.refl true

private def vertices1041 : Vector code1041.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1041.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1041.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1041.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1041.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1041.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1041.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1041.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1041.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1041.extra 4))⟩]

private def edges1041 : List (code1041.Vertex × code1041.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1041.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1041.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1041.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1041.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1041.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1041.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1041.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1041.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1041.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1041.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1041.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1041.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1041.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1041.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1041.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1041.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1041.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1041.extra 4))⟩, Sum.inl 3)]

private theorem increasing1041 : MostafaCompact.increasing (vertices1041.toList.map (vertexKey code1041)) = true := Eq.refl true

private theorem verticesChecked1041 : (letI := codeOrder code1041; vertexVector code1041.Vertex) = vertices1041 :=
  vertexVector_of_increasing code1041 vertices1041 increasing1041

private theorem edgesChecked1041 : ((orderedEdges code1041) == edges1041) = true := Eq.refl true

private theorem adjRaw1041 : ((predecessorsFrom code1041 vertices1041 edges1041).toList == adj1041.toList) = true := Eq.refl true

private theorem adjChecked1041 : (letI := codeOrder code1041; indexedPredecessors code1041.graph) = adj1041 := by
  rw [← predecessorsFrom_eq, verticesChecked1041, beq_iff_eq.mp edgesChecked1041]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1041)

private theorem serial1041 : serialCode code1041 = [16, 291, 307, 560, 563] := Eq.refl [16, 291, 307, 560, 563]

private theorem decoded1041 : decodeKey 4 [16, 291, 307, 560, 563] = some code1041 := by
  rw [← serial1041]
  exact decodeKey_serial code1041 (by decide) (by decide +kernel)

private def code1042 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 1, 2].get⟩

private def adj1042 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 7], [6, 10, 11], [1, 5], [9, 10, 12], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 4], [2, 12], [4, 11]]

private def witness1042 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (5, 2), (0, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (5, 2), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1042 : Vector Nat 13 := #v[0, 38, 35, 27, 35, 29, 31, 27, 29, 31, 16, 8, 8]

private theorem bfs1042 : bfsCheck 13 (adjData adj1042) (witnessData witness1042) = true := Eq.refl true

private theorem scores1042 : scoresCheck 13 2 (witnessData witness1042) scaled1042.toList = true := Eq.refl true

private theorem margin1042 : marginCheck 13 (adjData adj1042) scaled1042.toList = true := Eq.refl true

private def vertices1042 : Vector code1042.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1042.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1042.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1042.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1042.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1042.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1042.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1042.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1042.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1042.extra 4))⟩]

private def edges1042 : List (code1042.Vertex × code1042.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1042.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1042.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1042.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1042.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1042.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1042.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1042.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1042.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1042.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1042.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1042.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1042.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1042.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1042.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1042.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1042.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1042.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1042.extra 4))⟩, Sum.inl 3)]

private theorem increasing1042 : MostafaCompact.increasing (vertices1042.toList.map (vertexKey code1042)) = true := Eq.refl true

private theorem verticesChecked1042 : (letI := codeOrder code1042; vertexVector code1042.Vertex) = vertices1042 :=
  vertexVector_of_increasing code1042 vertices1042 increasing1042

private theorem edgesChecked1042 : ((orderedEdges code1042) == edges1042) = true := Eq.refl true

private theorem adjRaw1042 : ((predecessorsFrom code1042 vertices1042 edges1042).toList == adj1042.toList) = true := Eq.refl true

private theorem adjChecked1042 : (letI := codeOrder code1042; indexedPredecessors code1042.graph) = adj1042 := by
  rw [← predecessorsFrom_eq, verticesChecked1042, beq_iff_eq.mp edgesChecked1042]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1042)

private theorem serial1042 : serialCode code1042 = [16, 291, 307, 561, 562] := Eq.refl [16, 291, 307, 561, 562]

private theorem decoded1042 : decodeKey 4 [16, 291, 307, 561, 562] = some code1042 := by
  rw [← serial1042]
  exact decodeKey_serial code1042 (by decide) (by decide +kernel)

private def code1043 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 4, 0, 2].get⟩

private def adj1043 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 7], [4, 6, 11], [1, 5], [2, 10, 12], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [4, 9], [2, 12], [4, 11]]

private def witness1043 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 3), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (5, 2), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (6, 3), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (2, 2), (5, 2), (1, 1), (4, 2), (3, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1043 : Vector Nat 13 := #v[0, 116, 123, 91, 114, 97, 103, 73, 77, 83, 89, 16, 14]

private theorem bfs1043 : bfsCheck 13 (adjData adj1043) (witnessData witness1043) = true := Eq.refl true

private theorem scores1043 : scoresCheck 13 6 (witnessData witness1043) scaled1043.toList = true := Eq.refl true

private theorem margin1043 : marginCheck 13 (adjData adj1043) scaled1043.toList = true := Eq.refl true

private def vertices1043 : Vector code1043.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1043.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1043.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1043.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1043.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1043.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1043.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1043.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1043.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1043.extra 4))⟩]

private def edges1043 : List (code1043.Vertex × code1043.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1043.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1043.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1043.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1043.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1043.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1043.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1043.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1043.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1043.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1043.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1043.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1043.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1043.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1043.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1043.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1043.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1043.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1043.extra 4))⟩, Sum.inl 3)]

private theorem increasing1043 : MostafaCompact.increasing (vertices1043.toList.map (vertexKey code1043)) = true := Eq.refl true

private theorem verticesChecked1043 : (letI := codeOrder code1043; vertexVector code1043.Vertex) = vertices1043 :=
  vertexVector_of_increasing code1043 vertices1043 increasing1043

private theorem edgesChecked1043 : ((orderedEdges code1043) == edges1043) = true := Eq.refl true

private theorem adjRaw1043 : ((predecessorsFrom code1043 vertices1043 edges1043).toList == adj1043.toList) = true := Eq.refl true

private theorem adjChecked1043 : (letI := codeOrder code1043; indexedPredecessors code1043.graph) = adj1043 := by
  rw [← predecessorsFrom_eq, verticesChecked1043, beq_iff_eq.mp edgesChecked1043]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1043)

private theorem serial1043 : serialCode code1043 = [16, 291, 308, 560, 562] := Eq.refl [16, 291, 308, 560, 562]

private theorem decoded1043 : decodeKey 4 [16, 291, 308, 560, 562] = some code1043 := by
  rw [← serial1043]
  exact decodeKey_serial code1043 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1032).take 12 = [[16, 290, 306, 561, 564], [16, 290, 306, 562, 563], [16, 290, 307, 560, 564], [16, 290, 307, 561, 563], [16, 290, 307, 562, 562], [16, 290, 308, 560, 563], [16, 290, 308, 561, 562], [16, 290, 309, 560, 562], [16, 290, 309, 561, 561], [16, 291, 307, 560, 563], [16, 291, 307, 561, 562], [16, 291, 308, 560, 562]] :=
  Eq.refl [[16, 290, 306, 561, 564], [16, 290, 306, 562, 563], [16, 290, 307, 560, 564], [16, 290, 307, 561, 563], [16, 290, 307, 562, 562], [16, 290, 308, 560, 563], [16, 290, 308, 561, 562], [16, 290, 309, 560, 562], [16, 290, 309, 561, 561], [16, 291, 307, 560, 563], [16, 291, 307, 561, 562], [16, 291, 308, 560, 562]]

theorem slice1032 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1032 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1032 (MostafaFinal.strict_of_compact code1032 adj1032 witness1032
    scaled1032 2 adjChecked1032.symm bfs1032 scores1032 margin1032)
  (scoresOn_cons decoded1033 (MostafaFinal.strict_of_compact code1033 adj1033 witness1033
    scaled1033 2 adjChecked1033.symm bfs1033 scores1033 margin1033)
  (scoresOn_cons decoded1034 (MostafaFinal.strict_of_compact code1034 adj1034 witness1034
    scaled1034 6 adjChecked1034.symm bfs1034 scores1034 margin1034)
  (scoresOn_cons decoded1035 (MostafaFinal.strict_of_compact code1035 adj1035 witness1035
    scaled1035 2 adjChecked1035.symm bfs1035 scores1035 margin1035)
  (scoresOn_cons decoded1036 (MostafaFinal.strict_of_compact code1036 adj1036 witness1036
    scaled1036 6 adjChecked1036.symm bfs1036 scores1036 margin1036)
  (scoresOn_cons decoded1037 (MostafaFinal.strict_of_compact code1037 adj1037 witness1037
    scaled1037 2 adjChecked1037.symm bfs1037 scores1037 margin1037)
  (scoresOn_cons decoded1038 (MostafaFinal.strict_of_compact code1038 adj1038 witness1038
    scaled1038 2 adjChecked1038.symm bfs1038 scores1038 margin1038)
  (scoresOn_cons decoded1039 (MostafaFinal.strict_of_compact code1039 adj1039 witness1039
    scaled1039 6 adjChecked1039.symm bfs1039 scores1039 margin1039)
  (scoresOn_cons decoded1040 (MostafaFinal.strict_of_compact code1040 adj1040 witness1040
    scaled1040 2 adjChecked1040.symm bfs1040 scores1040 margin1040)
  (scoresOn_cons decoded1041 (MostafaFinal.strict_of_compact code1041 adj1041 witness1041
    scaled1041 2 adjChecked1041.symm bfs1041 scores1041 margin1041)
  (scoresOn_cons decoded1042 (MostafaFinal.strict_of_compact code1042 adj1042 witness1042
    scaled1042 2 adjChecked1042.symm bfs1042 scores1042 margin1042)
  (scoresOn_cons decoded1043 (MostafaFinal.strict_of_compact code1043 adj1043 witness1043
    scaled1043 6 adjChecked1043.symm bfs1043 scores1043 margin1043)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1032N12
