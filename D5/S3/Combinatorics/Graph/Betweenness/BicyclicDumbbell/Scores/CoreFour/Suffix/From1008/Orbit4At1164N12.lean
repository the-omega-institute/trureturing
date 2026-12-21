/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1164N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1164 through 1175. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1164N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1164 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 1, 2].get⟩

private def adj1164 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 9, 11], [7, 9, 12], [3, 8], [2, 5], [6, 10], [4, 5], [2, 8], [4, 12], [5, 11]]

private def witness1164 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (8, 1), (5, 1), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (7, 1), (8, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (5, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (4, 1), (5, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (3, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (2, 1), (4, 2), (1, 1), (0, 1)]]

private def scaled1164 : Vector Nat 13 := #v[0, 22, 75, 40, 38, 14, 54, 21, 64, 2, 70, 9, 3]

private theorem bfs1164 : bfsCheck 13 (adjData adj1164) (witnessData witness1164) = true := Eq.refl true

private theorem scores1164 : scoresCheck 13 2 (witnessData witness1164) scaled1164.toList = true := Eq.refl true

private theorem margin1164 : marginCheck 13 (adjData adj1164) scaled1164.toList = true := Eq.refl true

private def vertices1164 : Vector code1164.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1164.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1164.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1164.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1164.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1164.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1164.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1164.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1164.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1164.extra 4))⟩]

private def edges1164 : List (code1164.Vertex × code1164.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1164.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1164.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1164.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1164.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1164.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1164.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1164.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1164.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1164.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1164.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1164.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1164.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1164.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1164.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1164.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1164.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1164.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1164.extra 4))⟩, Sum.inl 3)]

private theorem increasing1164 : MostafaCompact.increasing (vertices1164.toList.map (vertexKey code1164)) = true := Eq.refl true

private theorem verticesChecked1164 : (letI := codeOrder code1164; vertexVector code1164.Vertex) = vertices1164 :=
  vertexVector_of_increasing code1164 vertices1164 increasing1164

private theorem edgesChecked1164 : ((orderedEdges code1164) == edges1164) = true := Eq.refl true

private theorem adjRaw1164 : ((predecessorsFrom code1164 vertices1164 edges1164).toList == adj1164.toList) = true := Eq.refl true

private theorem adjChecked1164 : (letI := codeOrder code1164; indexedPredecessors code1164.graph) = adj1164 := by
  rw [← predecessorsFrom_eq, verticesChecked1164, beq_iff_eq.mp edgesChecked1164]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1164)

private theorem serial1164 : serialCode code1164 = [21, 288, 305, 561, 562] := Eq.refl [21, 288, 305, 561, 562]

private theorem decoded1164 : decodeKey 4 [21, 288, 305, 561, 562] = some code1164 := by
  rw [← serial1164]
  exact decodeKey_serial code1164 (by decide) (by decide +kernel)

private def code1165 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 2, 0, 2].get⟩

private def adj1165 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 11], [4, 8, 12], [3, 9], [2, 8], [5, 7], [6, 10], [2, 9], [4, 12], [5, 11]]

private def witness1165 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (8, 1), (4, 1), (5, 1), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (7, 1), (3, 1), (4, 1), (7, 1), (8, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (6, 1), (2, 1), (3, 1), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (5, 1), (1, 1), (2, 1), (5, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (0, 1), (1, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 2), (5, 1), (3, 1), (3, 2), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 2), (1, 1), (6, 2), (3, 1), (2, 1), (5, 2), (4, 2), (1, 1), (0, 1)]]

private def scaled1165 : Vector Nat 13 := #v[0, 22, 76, 40, 46, 16, 54, 14, 4, 64, 70, 8, 2]

private theorem bfs1165 : bfsCheck 13 (adjData adj1165) (witnessData witness1165) = true := Eq.refl true

private theorem scores1165 : scoresCheck 13 2 (witnessData witness1165) scaled1165.toList = true := Eq.refl true

private theorem margin1165 : marginCheck 13 (adjData adj1165) scaled1165.toList = true := Eq.refl true

private def vertices1165 : Vector code1165.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1165.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1165.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1165.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1165.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1165.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1165.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1165.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1165.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1165.extra 4))⟩]

private def edges1165 : List (code1165.Vertex × code1165.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1165.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1165.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1165.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1165.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1165.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1165.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1165.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1165.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1165.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1165.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1165.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1165.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1165.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1165.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1165.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1165.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1165.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1165.extra 4))⟩, Sum.inl 3)]

private theorem increasing1165 : MostafaCompact.increasing (vertices1165.toList.map (vertexKey code1165)) = true := Eq.refl true

private theorem verticesChecked1165 : (letI := codeOrder code1165; vertexVector code1165.Vertex) = vertices1165 :=
  vertexVector_of_increasing code1165 vertices1165 increasing1165

private theorem edgesChecked1165 : ((orderedEdges code1165) == edges1165) = true := Eq.refl true

private theorem adjRaw1165 : ((predecessorsFrom code1165 vertices1165 edges1165).toList == adj1165.toList) = true := Eq.refl true

private theorem adjChecked1165 : (letI := codeOrder code1165; indexedPredecessors code1165.graph) = adj1165 := by
  rw [← predecessorsFrom_eq, verticesChecked1165, beq_iff_eq.mp edgesChecked1165]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1165)

private theorem serial1165 : serialCode code1165 = [21, 288, 306, 560, 562] := Eq.refl [21, 288, 306, 560, 562]

private theorem decoded1165 : decodeKey 4 [21, 288, 306, 560, 562] = some code1165 := by
  rw [← serial1165]
  exact decodeKey_serial code1165 (by decide) (by decide +kernel)

private def code1166 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 2, 1, 1].get⟩

private def adj1166 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 11], [1, 6], [2, 10, 12], [8, 10, 12], [3, 9], [2, 8], [5, 7], [6, 11], [4, 5], [2, 9], [4, 5]]

private def witness1166 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (9, 3), (3, 1), (7, 1), (8, 1), (4, 1), (8, 1), (5, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (8, 3), (2, 1), (6, 1), (7, 1), (3, 1), (7, 1), (4, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 3), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (7, 3), (1, 1), (5, 1), (6, 1), (2, 1), (6, 1), (3, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 2), (4, 1), (2, 1), (3, 3), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(9, 3), (8, 3), (3, 3), (7, 3), (2, 2), (0, 1), (6, 3), (2, 1), (1, 1), (5, 3), (1, 1), (4, 3), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (6, 3), (0, 1), (4, 1), (5, 1), (1, 1), (5, 1), (2, 1), (5, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (3, 3), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 3), (1, 1), (3, 1), (4, 1), (0, 1), (4, 1), (1, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (3, 2), (2, 1), (4, 1), (0, 1), (3, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 3), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (3, 2), (2, 1), (4, 1), (2, 2), (3, 1), (0, 1)]]

private def scaled1166 : Vector Nat 13 := #v[0, 66, 230, 120, 121, 25, 162, 58, 26, 192, 19, 210, 19]

private theorem bfs1166 : bfsCheck 13 (adjData adj1166) (witnessData witness1166) = true := Eq.refl true

private theorem scores1166 : scoresCheck 13 6 (witnessData witness1166) scaled1166.toList = true := Eq.refl true

private theorem margin1166 : marginCheck 13 (adjData adj1166) scaled1166.toList = true := Eq.refl true

private def vertices1166 : Vector code1166.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1166.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1166.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1166.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1166.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1166.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1166.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1166.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1166.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1166.extra 4))⟩]

private def edges1166 : List (code1166.Vertex × code1166.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1166.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1166.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1166.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1166.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1166.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1166.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1166.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1166.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1166.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1166.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1166.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1166.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1166.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1166.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1166.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1166.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1166.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1166.extra 4))⟩, Sum.inl 3)]

private theorem increasing1166 : MostafaCompact.increasing (vertices1166.toList.map (vertexKey code1166)) = true := Eq.refl true

private theorem verticesChecked1166 : (letI := codeOrder code1166; vertexVector code1166.Vertex) = vertices1166 :=
  vertexVector_of_increasing code1166 vertices1166 increasing1166

private theorem edgesChecked1166 : ((orderedEdges code1166) == edges1166) = true := Eq.refl true

private theorem adjRaw1166 : ((predecessorsFrom code1166 vertices1166 edges1166).toList == adj1166.toList) = true := Eq.refl true

private theorem adjChecked1166 : (letI := codeOrder code1166; indexedPredecessors code1166.graph) = adj1166 := by
  rw [← predecessorsFrom_eq, verticesChecked1166, beq_iff_eq.mp edgesChecked1166]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1166)

private theorem serial1166 : serialCode code1166 = [21, 288, 306, 561, 561] := Eq.refl [21, 288, 306, 561, 561]

private theorem decoded1166 : decodeKey 4 [21, 288, 306, 561, 561] = some code1166 := by
  rw [← serial1166]
  exact decodeKey_serial code1166 (by decide) (by decide +kernel)

private def code1167 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 1, 0, 2].get⟩

private def adj1167 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 11], [2, 4], [4, 8, 12], [3, 9], [2, 6], [7, 10], [2, 9], [4, 12], [6, 11]]

private def witness1167 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (5, 1), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (4, 1), (8, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 1), (7, 1), (7, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (1, 1), (2, 1), (2, 2), (6, 1), (3, 2), (5, 1), (4, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 2), (3, 2), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1)]]

private def scaled1167 : Vector Nat 13 := #v[0, 22, 74, 40, 22, 28, 22, 54, 28, 64, 70, 2, 2]

private theorem bfs1167 : bfsCheck 13 (adjData adj1167) (witnessData witness1167) = true := Eq.refl true

private theorem scores1167 : scoresCheck 13 2 (witnessData witness1167) scaled1167.toList = true := Eq.refl true

private theorem margin1167 : marginCheck 13 (adjData adj1167) scaled1167.toList = true := Eq.refl true

private def vertices1167 : Vector code1167.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1167.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1167.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1167.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1167.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1167.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1167.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1167.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1167.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1167.extra 4))⟩]

private def edges1167 : List (code1167.Vertex × code1167.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1167.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1167.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1167.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1167.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1167.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1167.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1167.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1167.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1167.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1167.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1167.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1167.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1167.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1167.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1167.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1167.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1167.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1167.extra 4))⟩, Sum.inl 3)]

private theorem increasing1167 : MostafaCompact.increasing (vertices1167.toList.map (vertexKey code1167)) = true := Eq.refl true

private theorem verticesChecked1167 : (letI := codeOrder code1167; vertexVector code1167.Vertex) = vertices1167 :=
  vertexVector_of_increasing code1167 vertices1167 increasing1167

private theorem edgesChecked1167 : ((orderedEdges code1167) == edges1167) = true := Eq.refl true

private theorem adjRaw1167 : ((predecessorsFrom code1167 vertices1167 edges1167).toList == adj1167.toList) = true := Eq.refl true

private theorem adjChecked1167 : (letI := codeOrder code1167; indexedPredecessors code1167.graph) = adj1167 := by
  rw [← predecessorsFrom_eq, verticesChecked1167, beq_iff_eq.mp edgesChecked1167]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1167)

private theorem serial1167 : serialCode code1167 = [21, 289, 305, 560, 562] := Eq.refl [21, 289, 305, 560, 562]

private theorem decoded1167 : decodeKey 4 [21, 289, 305, 560, 562] = some code1167 := by
  rw [← serial1167]
  exact decodeKey_serial code1167 (by decide) (by decide +kernel)

private def code1168 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 1, 1, 1].get⟩

private def adj1168 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 10, 12], [2, 4], [8, 10, 12], [3, 9], [2, 6], [7, 11], [4, 6], [2, 9], [4, 6]]

private def witness1168 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (9, 2), (5, 1), (9, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (8, 2), (4, 1), (8, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (7, 2), (3, 1), (7, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 2), (5, 1), (3, 3), (4, 1), (1, 1), (3, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (3, 3), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 2), (3, 3), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (6, 2), (2, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (3, 3), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (5, 2)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (0, 1), (4, 2), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (0, 1), (4, 2)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (2, 2), (4, 2), (0, 1)]]

private def scaled1168 : Vector Nat 13 := #v[0, 66, 226, 120, 61, 86, 61, 162, 86, 192, 7, 210, 7]

private theorem bfs1168 : bfsCheck 13 (adjData adj1168) (witnessData witness1168) = true := Eq.refl true

private theorem scores1168 : scoresCheck 13 6 (witnessData witness1168) scaled1168.toList = true := Eq.refl true

private theorem margin1168 : marginCheck 13 (adjData adj1168) scaled1168.toList = true := Eq.refl true

private def vertices1168 : Vector code1168.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1168.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1168.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1168.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1168.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1168.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1168.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1168.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1168.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1168.extra 4))⟩]

private def edges1168 : List (code1168.Vertex × code1168.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1168.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1168.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1168.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1168.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1168.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1168.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1168.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1168.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1168.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1168.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1168.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1168.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1168.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1168.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1168.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1168.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1168.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1168.extra 4))⟩, Sum.inl 3)]

private theorem increasing1168 : MostafaCompact.increasing (vertices1168.toList.map (vertexKey code1168)) = true := Eq.refl true

private theorem verticesChecked1168 : (letI := codeOrder code1168; vertexVector code1168.Vertex) = vertices1168 :=
  vertexVector_of_increasing code1168 vertices1168 increasing1168

private theorem edgesChecked1168 : ((orderedEdges code1168) == edges1168) = true := Eq.refl true

private theorem adjRaw1168 : ((predecessorsFrom code1168 vertices1168 edges1168).toList == adj1168.toList) = true := Eq.refl true

private theorem adjChecked1168 : (letI := codeOrder code1168; indexedPredecessors code1168.graph) = adj1168 := by
  rw [← predecessorsFrom_eq, verticesChecked1168, beq_iff_eq.mp edgesChecked1168]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1168)

private theorem serial1168 : serialCode code1168 = [21, 289, 305, 561, 561] := Eq.refl [21, 289, 305, 561, 561]

private theorem decoded1168 : decodeKey 4 [21, 289, 305, 561, 561] = some code1168 := by
  rw [← serial1168]
  exact decodeKey_serial code1168 (by decide) (by decide +kernel)

private def code1169 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 0, 3].get⟩

private def adj1169 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 12], [1, 6], [2, 5, 9], [2, 4, 11], [3, 7], [6, 8], [7, 12], [4, 10], [9, 11], [5, 10], [2, 8]]

private def witness1169 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (5, 1), (9, 1), (10, 2), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (4, 1), (8, 1), (9, 2), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 1), (2, 1), (7, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (1, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]

private def scaled1169 : Vector Nat 13 := #v[0, 22, 70, 40, 26, 26, 54, 64, 70, 10, 2, 10, 72]

private theorem bfs1169 : bfsCheck 13 (adjData adj1169) (witnessData witness1169) = true := Eq.refl true

private theorem scores1169 : scoresCheck 13 2 (witnessData witness1169) scaled1169.toList = true := Eq.refl true

private theorem margin1169 : marginCheck 13 (adjData adj1169) scaled1169.toList = true := Eq.refl true

private def vertices1169 : Vector code1169.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1169.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1169.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1169.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1169.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1169.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1169.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1169.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1169.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1169.extra 0))⟩]

private def edges1169 : List (code1169.Vertex × code1169.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1169.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1169.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1169.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1169.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1169.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1169.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1169.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1169.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1169.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1169.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1169.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1169.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1169.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1169.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1169.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1169.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1169.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1169.extra 4))⟩, Sum.inl 3)]

private theorem increasing1169 : MostafaCompact.increasing (vertices1169.toList.map (vertexKey code1169)) = true := Eq.refl true

private theorem verticesChecked1169 : (letI := codeOrder code1169; vertexVector code1169.Vertex) = vertices1169 :=
  vertexVector_of_increasing code1169 vertices1169 increasing1169

private theorem edgesChecked1169 : ((orderedEdges code1169) == edges1169) = true := Eq.refl true

private theorem adjRaw1169 : ((predecessorsFrom code1169 vertices1169 edges1169).toList == adj1169.toList) = true := Eq.refl true

private theorem adjChecked1169 : (letI := codeOrder code1169; indexedPredecessors code1169.graph) = adj1169 := by
  rw [← predecessorsFrom_eq, verticesChecked1169, beq_iff_eq.mp edgesChecked1169]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1169)

private theorem serial1169 : serialCode code1169 = [22, 288, 304, 560, 563] := Eq.refl [22, 288, 304, 560, 563]

private theorem decoded1169 : decodeKey 4 [22, 288, 304, 560, 563] = some code1169 := by
  rw [← serial1169]
  exact decodeKey_serial code1169 (by decide) (by decide +kernel)

private def code1170 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 1, 2].get⟩

private def adj1170 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 12], [1, 6], [2, 8, 10], [2, 8, 11], [3, 7], [6, 9], [4, 5], [7, 12], [4, 11], [5, 10], [2, 9]]

private def witness1170 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (9, 2), (5, 1), (9, 1), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (8, 2), (4, 1), (8, 1), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 2), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (7, 2), (3, 1), (7, 1), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 2), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 2), (0, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (6, 2), (2, 1), (6, 1), (6, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (5, 2), (1, 1), (5, 1), (5, 1), (2, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (1, 1), (6, 2), (5, 2), (0, 1), (4, 2), (2, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 2), (0, 1), (4, 1), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (1, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (3, 1), (3, 1), (0, 1)]]

private def scaled1170 : Vector Nat 13 := #v[0, 22, 71, 40, 26, 26, 54, 64, 1, 70, 2, 2, 72]

private theorem bfs1170 : bfsCheck 13 (adjData adj1170) (witnessData witness1170) = true := Eq.refl true

private theorem scores1170 : scoresCheck 13 2 (witnessData witness1170) scaled1170.toList = true := Eq.refl true

private theorem margin1170 : marginCheck 13 (adjData adj1170) scaled1170.toList = true := Eq.refl true

private def vertices1170 : Vector code1170.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1170.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1170.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1170.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1170.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1170.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1170.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1170.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1170.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1170.extra 0))⟩]

private def edges1170 : List (code1170.Vertex × code1170.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1170.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1170.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1170.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1170.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1170.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1170.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1170.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1170.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1170.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1170.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1170.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1170.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1170.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1170.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1170.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1170.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1170.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1170.extra 4))⟩, Sum.inl 3)]

private theorem increasing1170 : MostafaCompact.increasing (vertices1170.toList.map (vertexKey code1170)) = true := Eq.refl true

private theorem verticesChecked1170 : (letI := codeOrder code1170; vertexVector code1170.Vertex) = vertices1170 :=
  vertexVector_of_increasing code1170 vertices1170 increasing1170

private theorem edgesChecked1170 : ((orderedEdges code1170) == edges1170) = true := Eq.refl true

private theorem adjRaw1170 : ((predecessorsFrom code1170 vertices1170 edges1170).toList == adj1170.toList) = true := Eq.refl true

private theorem adjChecked1170 : (letI := codeOrder code1170; indexedPredecessors code1170.graph) = adj1170 := by
  rw [← predecessorsFrom_eq, verticesChecked1170, beq_iff_eq.mp edgesChecked1170]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1170)

private theorem serial1170 : serialCode code1170 = [22, 288, 304, 561, 562] := Eq.refl [22, 288, 304, 561, 562]

private theorem decoded1170 : decodeKey 4 [22, 288, 304, 561, 562] = some code1170 := by
  rw [← serial1170]
  exact decodeKey_serial code1170 (by decide) (by decide +kernel)

private def code1171 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 1, 0, 2].get⟩

private def adj1171 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 12], [1, 6], [2, 5, 10], [4, 7, 11], [3, 8], [2, 5], [6, 9], [8, 12], [4, 11], [5, 10], [2, 9]]

private def witness1171 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 2), (3, 1), (8, 1), (4, 1), (5, 1), (9, 1), (10, 3), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 2), (2, 1), (7, 1), (3, 1), (4, 1), (8, 1), (9, 3), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 2), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 3), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 2), (1, 1), (6, 1), (2, 1), (3, 1), (7, 1), (8, 3), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (2, 2), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 2), (1, 1), (3, 2)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (0, 1), (5, 1), (1, 1), (2, 1), (6, 1), (7, 3), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 2), (1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (3, 3), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (1, 1), (4, 1), (0, 1), (1, 1), (5, 1), (6, 3), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 3), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 2), (6, 1), (3, 3), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(10, 3), (9, 3), (3, 3), (8, 3), (2, 2), (1, 1), (7, 3), (2, 1), (6, 3), (5, 3), (1, 1), (0, 1), (4, 3)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 3), (0, 1)]]

private def scaled1171 : Vector Nat 13 := #v[0, 66, 215, 120, 111, 48, 162, 40, 192, 210, 19, 5, 216]

private theorem bfs1171 : bfsCheck 13 (adjData adj1171) (witnessData witness1171) = true := Eq.refl true

private theorem scores1171 : scoresCheck 13 6 (witnessData witness1171) scaled1171.toList = true := Eq.refl true

private theorem margin1171 : marginCheck 13 (adjData adj1171) scaled1171.toList = true := Eq.refl true

private def vertices1171 : Vector code1171.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1171.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1171.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1171.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1171.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1171.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1171.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1171.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1171.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1171.extra 0))⟩]

private def edges1171 : List (code1171.Vertex × code1171.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1171.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1171.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1171.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1171.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1171.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1171.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1171.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1171.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1171.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1171.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1171.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1171.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1171.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1171.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1171.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1171.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1171.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1171.extra 4))⟩, Sum.inl 3)]

private theorem increasing1171 : MostafaCompact.increasing (vertices1171.toList.map (vertexKey code1171)) = true := Eq.refl true

private theorem verticesChecked1171 : (letI := codeOrder code1171; vertexVector code1171.Vertex) = vertices1171 :=
  vertexVector_of_increasing code1171 vertices1171 increasing1171

private theorem edgesChecked1171 : ((orderedEdges code1171) == edges1171) = true := Eq.refl true

private theorem adjRaw1171 : ((predecessorsFrom code1171 vertices1171 edges1171).toList == adj1171.toList) = true := Eq.refl true

private theorem adjChecked1171 : (letI := codeOrder code1171; indexedPredecessors code1171.graph) = adj1171 := by
  rw [← predecessorsFrom_eq, verticesChecked1171, beq_iff_eq.mp edgesChecked1171]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1171)

private theorem serial1171 : serialCode code1171 = [22, 288, 305, 560, 562] := Eq.refl [22, 288, 305, 560, 562]

private theorem decoded1171 : decodeKey 4 [22, 288, 305, 560, 562] = some code1171 := by
  rw [← serial1171]
  exact decodeKey_serial code1171 (by decide) (by decide +kernel)

private def code1172 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 1, 1, 1].get⟩

private def adj1172 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 7, 12], [1, 6], [2, 9, 11], [7, 9, 11], [3, 8], [2, 5], [6, 10], [4, 5], [8, 12], [4, 5], [2, 10]]

private def witness1172 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 1), (3, 1), (8, 1), (4, 1), (9, 1), (5, 1), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 1), (2, 1), (7, 1), (3, 1), (8, 1), (4, 1), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 1), (1, 1), (6, 1), (2, 1), (7, 1), (3, 1), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 2), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 2), (0, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (0, 1), (5, 1), (1, 1), (6, 1), (2, 1), (6, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (1, 1), (4, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (1, 1), (6, 1), (2, 1), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (1, 1), (6, 1), (2, 1), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1)]]

private def scaled1172 : Vector Nat 13 := #v[0, 22, 72, 40, 33, 5, 54, 16, 64, 1, 70, 1, 72]

private theorem bfs1172 : bfsCheck 13 (adjData adj1172) (witnessData witness1172) = true := Eq.refl true

private theorem scores1172 : scoresCheck 13 2 (witnessData witness1172) scaled1172.toList = true := Eq.refl true

private theorem margin1172 : marginCheck 13 (adjData adj1172) scaled1172.toList = true := Eq.refl true

private def vertices1172 : Vector code1172.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1172.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1172.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1172.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1172.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1172.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1172.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1172.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1172.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1172.extra 0))⟩]

private def edges1172 : List (code1172.Vertex × code1172.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1172.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1172.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1172.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1172.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1172.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1172.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1172.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1172.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1172.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1172.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1172.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1172.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1172.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1172.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1172.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1172.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1172.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1172.extra 4))⟩, Sum.inl 3)]

private theorem increasing1172 : MostafaCompact.increasing (vertices1172.toList.map (vertexKey code1172)) = true := Eq.refl true

private theorem verticesChecked1172 : (letI := codeOrder code1172; vertexVector code1172.Vertex) = vertices1172 :=
  vertexVector_of_increasing code1172 vertices1172 increasing1172

private theorem edgesChecked1172 : ((orderedEdges code1172) == edges1172) = true := Eq.refl true

private theorem adjRaw1172 : ((predecessorsFrom code1172 vertices1172 edges1172).toList == adj1172.toList) = true := Eq.refl true

private theorem adjChecked1172 : (letI := codeOrder code1172; indexedPredecessors code1172.graph) = adj1172 := by
  rw [← predecessorsFrom_eq, verticesChecked1172, beq_iff_eq.mp edgesChecked1172]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1172)

private theorem serial1172 : serialCode code1172 = [22, 288, 305, 561, 561] := Eq.refl [22, 288, 305, 561, 561]

private theorem decoded1172 : decodeKey 4 [22, 288, 305, 561, 561] = some code1172 := by
  rw [← serial1172]
  exact decodeKey_serial code1172 (by decide) (by decide +kernel)

private def code1173 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 0, 0, 2].get⟩

private def adj1173 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 12], [1, 6], [2, 5, 9], [2, 4, 10], [3, 7], [6, 8], [7, 11], [4, 10], [5, 9], [8, 12], [2, 11]]

private def witness1173 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (9, 1), (3, 1), (4, 1), (5, 1), (10, 1), (10, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (8, 1), (2, 1), (3, 1), (4, 1), (9, 1), (9, 1), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (7, 1), (1, 1), (2, 1), (3, 1), (8, 1), (8, 1), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (1, 1), (6, 1), (5, 1), (4, 1), (1, 1), (2, 2), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (1, 1), (0, 1), (6, 1), (5, 1), (4, 1), (2, 2), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (6, 1), (0, 1), (1, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (1, 1), (2, 2), (7, 1), (6, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(10, 1), (9, 1), (2, 1), (8, 1), (2, 2), (1, 1), (7, 1), (6, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled1173 : Vector Nat 13 := #v[0, 22, 64, 40, 19, 19, 54, 64, 70, 1, 1, 72, 70]

private theorem bfs1173 : bfsCheck 13 (adjData adj1173) (witnessData witness1173) = true := Eq.refl true

private theorem scores1173 : scoresCheck 13 2 (witnessData witness1173) scaled1173.toList = true := Eq.refl true

private theorem margin1173 : marginCheck 13 (adjData adj1173) scaled1173.toList = true := Eq.refl true

private def vertices1173 : Vector code1173.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1173.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1173.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1173.extra 0))⟩]

private def edges1173 : List (code1173.Vertex × code1173.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1173.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1173.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1173.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1173.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1173.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1173.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1173.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1173.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1173.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1173.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1173.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1173.extra 4))⟩, Sum.inl 3)]

private theorem increasing1173 : MostafaCompact.increasing (vertices1173.toList.map (vertexKey code1173)) = true := Eq.refl true

private theorem verticesChecked1173 : (letI := codeOrder code1173; vertexVector code1173.Vertex) = vertices1173 :=
  vertexVector_of_increasing code1173 vertices1173 increasing1173

private theorem edgesChecked1173 : ((orderedEdges code1173) == edges1173) = true := Eq.refl true

private theorem adjRaw1173 : ((predecessorsFrom code1173 vertices1173 edges1173).toList == adj1173.toList) = true := Eq.refl true

private theorem adjChecked1173 : (letI := codeOrder code1173; indexedPredecessors code1173.graph) = adj1173 := by
  rw [← predecessorsFrom_eq, verticesChecked1173, beq_iff_eq.mp edgesChecked1173]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1173)

private theorem serial1173 : serialCode code1173 = [23, 288, 304, 560, 562] := Eq.refl [23, 288, 304, 560, 562]

private theorem decoded1173 : decodeKey 4 [23, 288, 304, 560, 562] = some code1173 := by
  rw [← serial1173]
  exact decodeKey_serial code1173 (by decide) (by decide +kernel)

private def code1174 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[7, 0, 0, 1, 1].get⟩

private def adj1174 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 12], [1, 6], [2, 8, 10], [2, 8, 10], [3, 7], [6, 9], [4, 5], [7, 11], [4, 5], [9, 12], [2, 11]]

private def witness1174 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (8, 1), (2, 1), (9, 1), (9, 1), (3, 1), (4, 1), (10, 2), (5, 1), (10, 2), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (7, 1), (1, 1), (8, 1), (8, 1), (2, 1), (3, 1), (9, 2), (4, 1), (9, 2), (5, 1), (6, 1)], #v[(8, 1), (7, 1), (0, 1), (6, 1), (1, 1), (1, 1), (5, 1), (4, 1), (2, 2), (3, 1), (2, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (6, 1), (0, 1), (7, 1), (7, 1), (1, 1), (2, 1), (8, 2), (3, 1), (8, 2), (4, 1), (5, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (0, 1), (2, 3), (6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (1, 1), (7, 1), (2, 3), (0, 1), (6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (5, 1), (1, 1), (6, 1), (6, 1), (0, 1), (1, 1), (7, 2), (2, 1), (7, 2), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (1, 1), (0, 1), (6, 2), (1, 1), (6, 2), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (2, 2), (8, 2), (1, 1), (1, 1), (7, 2), (6, 2), (0, 1), (5, 2), (2, 2), (4, 2), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (5, 2), (0, 1), (5, 2), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (2, 2), (8, 2), (1, 1), (1, 1), (7, 2), (6, 2), (2, 2), (5, 2), (0, 1), (4, 2), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (4, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (3, 2), (2, 1), (3, 2), (1, 1), (0, 1)]]

private def scaled1174 : Vector Nat 13 := #v[0, 66, 194, 120, 57, 57, 162, 192, 2, 210, 2, 216, 210]

private theorem bfs1174 : bfsCheck 13 (adjData adj1174) (witnessData witness1174) = true := Eq.refl true

private theorem scores1174 : scoresCheck 13 6 (witnessData witness1174) scaled1174.toList = true := Eq.refl true

private theorem margin1174 : marginCheck 13 (adjData adj1174) scaled1174.toList = true := Eq.refl true

private def vertices1174 : Vector code1174.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1174.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1174.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1174.extra 0))⟩]

private def edges1174 : List (code1174.Vertex × code1174.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1174.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1174.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1174.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1174.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1174.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1174.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1174.extra 0))⟩), (Sum.inr ⟨0, (⟨6, by decide⟩ : Fin (code1174.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1174.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1174.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1174.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1174.extra 4))⟩, Sum.inl 3)]

private theorem increasing1174 : MostafaCompact.increasing (vertices1174.toList.map (vertexKey code1174)) = true := Eq.refl true

private theorem verticesChecked1174 : (letI := codeOrder code1174; vertexVector code1174.Vertex) = vertices1174 :=
  vertexVector_of_increasing code1174 vertices1174 increasing1174

private theorem edgesChecked1174 : ((orderedEdges code1174) == edges1174) = true := Eq.refl true

private theorem adjRaw1174 : ((predecessorsFrom code1174 vertices1174 edges1174).toList == adj1174.toList) = true := Eq.refl true

private theorem adjChecked1174 : (letI := codeOrder code1174; indexedPredecessors code1174.graph) = adj1174 := by
  rw [← predecessorsFrom_eq, verticesChecked1174, beq_iff_eq.mp edgesChecked1174]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1174)

private theorem serial1174 : serialCode code1174 = [23, 288, 304, 561, 561] := Eq.refl [23, 288, 304, 561, 561]

private theorem decoded1174 : decodeKey 4 [23, 288, 304, 561, 561] = some code1174 := by
  rw [← serial1174]
  exact decodeKey_serial code1174 (by decide) (by decide +kernel)

private def code1175 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 0, 10].get⟩

private def adj1175 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 3, 4], [1, 2, 13], [2, 5], [4, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1175 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2)], #v[(7, 1), (6, 1), (5, 1), (6, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 1), (6, 1), (6, 2), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (5, 1), (4, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1175 : Vector Nat 14 := #v[0, 24, 45, 45, 41, 37, 33, 29, 25, 25, 29, 33, 37, 41]

private theorem bfs1175 : bfsCheck 14 (adjData adj1175) (witnessData witness1175) = true := Eq.refl true

private theorem scores1175 : scoresCheck 14 2 (witnessData witness1175) scaled1175.toList = true := Eq.refl true

private theorem margin1175 : marginCheck 14 (adjData adj1175) scaled1175.toList = true := Eq.refl true

private def vertices1175 : Vector code1175.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1175.extra 4))⟩]

private def edges1175 : List (code1175.Vertex × code1175.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1175.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1175.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1175.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1175.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1175.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1175.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1175.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1175.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1175.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1175.extra 4))⟩), (Sum.inr ⟨4, (⟨9, by decide⟩ : Fin (code1175.extra 4))⟩, Sum.inl 3)]

private theorem increasing1175 : MostafaCompact.increasing (vertices1175.toList.map (vertexKey code1175)) = true := Eq.refl true

private theorem verticesChecked1175 : (letI := codeOrder code1175; vertexVector code1175.Vertex) = vertices1175 :=
  vertexVector_of_increasing code1175 vertices1175 increasing1175

private theorem edgesChecked1175 : ((orderedEdges code1175) == edges1175) = true := Eq.refl true

private theorem adjRaw1175 : ((predecessorsFrom code1175 vertices1175 edges1175).toList == adj1175.toList) = true := Eq.refl true

private theorem adjChecked1175 : (letI := codeOrder code1175; indexedPredecessors code1175.graph) = adj1175 := by
  rw [← predecessorsFrom_eq, verticesChecked1175, beq_iff_eq.mp edgesChecked1175]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1175)

private theorem serial1175 : serialCode code1175 = [16, 288, 304, 560, 570] := Eq.refl [16, 288, 304, 560, 570]

private theorem decoded1175 : decodeKey 4 [16, 288, 304, 560, 570] = some code1175 := by
  rw [← serial1175]
  exact decodeKey_serial code1175 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1164).take 12 = [[21, 288, 305, 561, 562], [21, 288, 306, 560, 562], [21, 288, 306, 561, 561], [21, 289, 305, 560, 562], [21, 289, 305, 561, 561], [22, 288, 304, 560, 563], [22, 288, 304, 561, 562], [22, 288, 305, 560, 562], [22, 288, 305, 561, 561], [23, 288, 304, 560, 562], [23, 288, 304, 561, 561], [16, 288, 304, 560, 570]] :=
  Eq.refl [[21, 288, 305, 561, 562], [21, 288, 306, 560, 562], [21, 288, 306, 561, 561], [21, 289, 305, 560, 562], [21, 289, 305, 561, 561], [22, 288, 304, 560, 563], [22, 288, 304, 561, 562], [22, 288, 305, 560, 562], [22, 288, 305, 561, 561], [23, 288, 304, 560, 562], [23, 288, 304, 561, 561], [16, 288, 304, 560, 570]]

theorem slice1164 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1164 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1164 (MostafaFinal.strict_of_compact code1164 adj1164 witness1164
    scaled1164 2 adjChecked1164.symm bfs1164 scores1164 margin1164)
  (scoresOn_cons decoded1165 (MostafaFinal.strict_of_compact code1165 adj1165 witness1165
    scaled1165 2 adjChecked1165.symm bfs1165 scores1165 margin1165)
  (scoresOn_cons decoded1166 (MostafaFinal.strict_of_compact code1166 adj1166 witness1166
    scaled1166 6 adjChecked1166.symm bfs1166 scores1166 margin1166)
  (scoresOn_cons decoded1167 (MostafaFinal.strict_of_compact code1167 adj1167 witness1167
    scaled1167 2 adjChecked1167.symm bfs1167 scores1167 margin1167)
  (scoresOn_cons decoded1168 (MostafaFinal.strict_of_compact code1168 adj1168 witness1168
    scaled1168 6 adjChecked1168.symm bfs1168 scores1168 margin1168)
  (scoresOn_cons decoded1169 (MostafaFinal.strict_of_compact code1169 adj1169 witness1169
    scaled1169 2 adjChecked1169.symm bfs1169 scores1169 margin1169)
  (scoresOn_cons decoded1170 (MostafaFinal.strict_of_compact code1170 adj1170 witness1170
    scaled1170 2 adjChecked1170.symm bfs1170 scores1170 margin1170)
  (scoresOn_cons decoded1171 (MostafaFinal.strict_of_compact code1171 adj1171 witness1171
    scaled1171 6 adjChecked1171.symm bfs1171 scores1171 margin1171)
  (scoresOn_cons decoded1172 (MostafaFinal.strict_of_compact code1172 adj1172 witness1172
    scaled1172 2 adjChecked1172.symm bfs1172 scores1172 margin1172)
  (scoresOn_cons decoded1173 (MostafaFinal.strict_of_compact code1173 adj1173 witness1173
    scaled1173 2 adjChecked1173.symm bfs1173 scores1173 margin1173)
  (scoresOn_cons decoded1174 (MostafaFinal.strict_of_compact code1174 adj1174 witness1174
    scaled1174 6 adjChecked1174.symm bfs1174 scores1174 margin1174)
  (scoresOn_cons decoded1175 (MostafaFinal.strict_of_compact code1175 adj1175 witness1175
    scaled1175 2 adjChecked1175.symm bfs1175 scores1175 margin1175)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1164N12
