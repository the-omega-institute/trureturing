/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1092N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1092 through 1103. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1092N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1092 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 1, 6].get⟩

private def adj1092 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7], [2, 6, 12], [4, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1092 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1092 : Vector Nat 13 := #v[0, 22, 60, 40, 40, 40, 6, 28, 20, 12, 12, 20, 28]

private theorem bfs1092 : bfsCheck 13 (adjData adj1092) (witnessData witness1092) = true := Eq.refl true

private theorem scores1092 : scoresCheck 13 2 (witnessData witness1092) scaled1092.toList = true := Eq.refl true

private theorem margin1092 : marginCheck 13 (adjData adj1092) scaled1092.toList = true := Eq.refl true

private def vertices1092 : Vector code1092.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1092.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1092.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1092.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1092.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1092.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1092.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1092.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1092.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1092.extra 4))⟩]

private def edges1092 : List (code1092.Vertex × code1092.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1092.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1092.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1092.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1092.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1092.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1092.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1092.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1092.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1092.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1092.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1092.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1092.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1092.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1092.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1092.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1092.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1092.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1092.extra 4))⟩, Sum.inl 3)]

private theorem increasing1092 : MostafaCompact.increasing (vertices1092.toList.map (vertexKey code1092)) = true := Eq.refl true

private theorem verticesChecked1092 : (letI := codeOrder code1092; vertexVector code1092.Vertex) = vertices1092 :=
  vertexVector_of_increasing code1092 vertices1092 increasing1092

private theorem edgesChecked1092 : ((orderedEdges code1092) == edges1092) = true := Eq.refl true

private theorem adjRaw1092 : ((predecessorsFrom code1092 vertices1092 edges1092).toList == adj1092.toList) = true := Eq.refl true

private theorem adjChecked1092 : (letI := codeOrder code1092; indexedPredecessors code1092.graph) = adj1092 := by
  rw [← predecessorsFrom_eq, verticesChecked1092, beq_iff_eq.mp edgesChecked1092]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1092)

private theorem serial1092 : serialCode code1092 = [18, 288, 304, 561, 566] := Eq.refl [18, 288, 304, 561, 566]

private theorem decoded1092 : decodeKey 4 [18, 288, 304, 561, 566] = some code1092 := by
  rw [← serial1092]
  exact decodeKey_serial code1092 (by decide) (by decide +kernel)

private def code1093 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 2, 5].get⟩

private def adj1093 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 7, 12], [4, 7], [5, 6], [4, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1093 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1093 : Vector Nat 13 := #v[0, 22, 63, 40, 42, 42, 6, 6, 24, 14, 9, 14, 24]

private theorem bfs1093 : bfsCheck 13 (adjData adj1093) (witnessData witness1093) = true := Eq.refl true

private theorem scores1093 : scoresCheck 13 2 (witnessData witness1093) scaled1093.toList = true := Eq.refl true

private theorem margin1093 : marginCheck 13 (adjData adj1093) scaled1093.toList = true := Eq.refl true

private def vertices1093 : Vector code1093.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1093.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1093.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1093.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1093.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1093.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1093.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1093.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1093.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1093.extra 4))⟩]

private def edges1093 : List (code1093.Vertex × code1093.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1093.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1093.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1093.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1093.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1093.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1093.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1093.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1093.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1093.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1093.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1093.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1093.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1093.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1093.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1093.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1093.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1093.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1093.extra 4))⟩, Sum.inl 3)]

private theorem increasing1093 : MostafaCompact.increasing (vertices1093.toList.map (vertexKey code1093)) = true := Eq.refl true

private theorem verticesChecked1093 : (letI := codeOrder code1093; vertexVector code1093.Vertex) = vertices1093 :=
  vertexVector_of_increasing code1093 vertices1093 increasing1093

private theorem edgesChecked1093 : ((orderedEdges code1093) == edges1093) = true := Eq.refl true

private theorem adjRaw1093 : ((predecessorsFrom code1093 vertices1093 edges1093).toList == adj1093.toList) = true := Eq.refl true

private theorem adjChecked1093 : (letI := codeOrder code1093; indexedPredecessors code1093.graph) = adj1093 := by
  rw [← predecessorsFrom_eq, verticesChecked1093, beq_iff_eq.mp edgesChecked1093]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1093)

private theorem serial1093 : serialCode code1093 = [18, 288, 304, 562, 565] := Eq.refl [18, 288, 304, 562, 565]

private theorem decoded1093 : decodeKey 4 [18, 288, 304, 562, 565] = some code1093 := by
  rw [← serial1093]
  exact decodeKey_serial code1093 (by decide) (by decide +kernel)

private def code1094 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 3, 4].get⟩

private def adj1094 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 9], [2, 8, 12], [4, 7], [6, 8], [5, 7], [4, 10], [9, 11], [10, 12], [5, 11]]

private def witness1094 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1094 : Vector Nat 13 := #v[0, 22, 64, 40, 44, 44, 12, 6, 12, 18, 8, 8, 18]

private theorem bfs1094 : bfsCheck 13 (adjData adj1094) (witnessData witness1094) = true := Eq.refl true

private theorem scores1094 : scoresCheck 13 2 (witnessData witness1094) scaled1094.toList = true := Eq.refl true

private theorem margin1094 : marginCheck 13 (adjData adj1094) scaled1094.toList = true := Eq.refl true

private def vertices1094 : Vector code1094.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1094.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1094.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1094.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1094.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1094.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1094.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1094.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1094.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1094.extra 4))⟩]

private def edges1094 : List (code1094.Vertex × code1094.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1094.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1094.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1094.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1094.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1094.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1094.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1094.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1094.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1094.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1094.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1094.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1094.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1094.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1094.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1094.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1094.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1094.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1094.extra 4))⟩, Sum.inl 3)]

private theorem increasing1094 : MostafaCompact.increasing (vertices1094.toList.map (vertexKey code1094)) = true := Eq.refl true

private theorem verticesChecked1094 : (letI := codeOrder code1094; vertexVector code1094.Vertex) = vertices1094 :=
  vertexVector_of_increasing code1094 vertices1094 increasing1094

private theorem edgesChecked1094 : ((orderedEdges code1094) == edges1094) = true := Eq.refl true

private theorem adjRaw1094 : ((predecessorsFrom code1094 vertices1094 edges1094).toList == adj1094.toList) = true := Eq.refl true

private theorem adjChecked1094 : (letI := codeOrder code1094; indexedPredecessors code1094.graph) = adj1094 := by
  rw [← predecessorsFrom_eq, verticesChecked1094, beq_iff_eq.mp edgesChecked1094]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1094)

private theorem serial1094 : serialCode code1094 = [18, 288, 304, 563, 564] := Eq.refl [18, 288, 304, 563, 564]

private theorem decoded1094 : decodeKey 4 [18, 288, 304, 563, 564] = some code1094 := by
  rw [← serial1094]
  exact decodeKey_serial code1094 (by decide) (by decide +kernel)

private def code1095 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 0, 6].get⟩

private def adj1095 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 6, 12], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1095 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 2), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 3), (7, 3), (5, 3), (6, 3), (4, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1095 : Vector Nat 13 := #v[0, 66, 173, 120, 167, 122, 44, 93, 63, 35, 29, 51, 81]

private theorem bfs1095 : bfsCheck 13 (adjData adj1095) (witnessData witness1095) = true := Eq.refl true

private theorem scores1095 : scoresCheck 13 6 (witnessData witness1095) scaled1095.toList = true := Eq.refl true

private theorem margin1095 : marginCheck 13 (adjData adj1095) scaled1095.toList = true := Eq.refl true

private def vertices1095 : Vector code1095.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1095.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1095.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1095.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1095.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1095.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1095.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1095.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1095.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1095.extra 4))⟩]

private def edges1095 : List (code1095.Vertex × code1095.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1095.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1095.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1095.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1095.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1095.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1095.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1095.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1095.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1095.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1095.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1095.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1095.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1095.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1095.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1095.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1095.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1095.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1095.extra 4))⟩, Sum.inl 3)]

private theorem increasing1095 : MostafaCompact.increasing (vertices1095.toList.map (vertexKey code1095)) = true := Eq.refl true

private theorem verticesChecked1095 : (letI := codeOrder code1095; vertexVector code1095.Vertex) = vertices1095 :=
  vertexVector_of_increasing code1095 vertices1095 increasing1095

private theorem edgesChecked1095 : ((orderedEdges code1095) == edges1095) = true := Eq.refl true

private theorem adjRaw1095 : ((predecessorsFrom code1095 vertices1095 edges1095).toList == adj1095.toList) = true := Eq.refl true

private theorem adjChecked1095 : (letI := codeOrder code1095; indexedPredecessors code1095.graph) = adj1095 := by
  rw [← predecessorsFrom_eq, verticesChecked1095, beq_iff_eq.mp edgesChecked1095]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1095)

private theorem serial1095 : serialCode code1095 = [18, 288, 305, 560, 566] := Eq.refl [18, 288, 305, 560, 566]

private theorem decoded1095 : decodeKey 4 [18, 288, 305, 560, 566] = some code1095 := by
  rw [← serial1095]
  exact decodeKey_serial code1095 (by decide) (by decide +kernel)

private def code1096 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 1, 5].get⟩

private def adj1096 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [6, 7, 12], [2, 5], [4, 5], [4, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1096 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1096 : Vector Nat 13 := #v[0, 22, 60, 40, 45, 33, 24, 9, 27, 17, 9, 11, 21]

private theorem bfs1096 : bfsCheck 13 (adjData adj1096) (witnessData witness1096) = true := Eq.refl true

private theorem scores1096 : scoresCheck 13 2 (witnessData witness1096) scaled1096.toList = true := Eq.refl true

private theorem margin1096 : marginCheck 13 (adjData adj1096) scaled1096.toList = true := Eq.refl true

private def vertices1096 : Vector code1096.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1096.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1096.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1096.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1096.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1096.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1096.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1096.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1096.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1096.extra 4))⟩]

private def edges1096 : List (code1096.Vertex × code1096.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1096.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1096.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1096.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1096.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1096.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1096.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1096.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1096.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1096.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1096.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1096.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1096.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1096.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1096.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1096.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1096.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1096.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1096.extra 4))⟩, Sum.inl 3)]

private theorem increasing1096 : MostafaCompact.increasing (vertices1096.toList.map (vertexKey code1096)) = true := Eq.refl true

private theorem verticesChecked1096 : (letI := codeOrder code1096; vertexVector code1096.Vertex) = vertices1096 :=
  vertexVector_of_increasing code1096 vertices1096 increasing1096

private theorem edgesChecked1096 : ((orderedEdges code1096) == edges1096) = true := Eq.refl true

private theorem adjRaw1096 : ((predecessorsFrom code1096 vertices1096 edges1096).toList == adj1096.toList) = true := Eq.refl true

private theorem adjChecked1096 : (letI := codeOrder code1096; indexedPredecessors code1096.graph) = adj1096 := by
  rw [← predecessorsFrom_eq, verticesChecked1096, beq_iff_eq.mp edgesChecked1096]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1096)

private theorem serial1096 : serialCode code1096 = [18, 288, 305, 561, 565] := Eq.refl [18, 288, 305, 561, 565]

private theorem decoded1096 : decodeKey 4 [18, 288, 305, 561, 565] = some code1096 := by
  rw [← serial1096]
  exact decodeKey_serial code1096 (by decide) (by decide +kernel)

private def code1097 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 2, 4].get⟩

private def adj1097 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 8, 12], [2, 5], [4, 8], [5, 7], [4, 10], [9, 11], [10, 12], [5, 11]]

private def witness1097 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 3), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 3), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1097 : Vector Nat 13 := #v[0, 66, 187, 120, 136, 100, 79, 34, 25, 65, 37, 28, 47]

private theorem bfs1097 : bfsCheck 13 (adjData adj1097) (witnessData witness1097) = true := Eq.refl true

private theorem scores1097 : scoresCheck 13 6 (witnessData witness1097) scaled1097.toList = true := Eq.refl true

private theorem margin1097 : marginCheck 13 (adjData adj1097) scaled1097.toList = true := Eq.refl true

private def vertices1097 : Vector code1097.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1097.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1097.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1097.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1097.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1097.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1097.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1097.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1097.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1097.extra 4))⟩]

private def edges1097 : List (code1097.Vertex × code1097.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1097.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1097.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1097.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1097.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1097.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1097.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1097.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1097.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1097.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1097.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1097.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1097.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1097.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1097.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1097.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1097.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1097.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1097.extra 4))⟩, Sum.inl 3)]

private theorem increasing1097 : MostafaCompact.increasing (vertices1097.toList.map (vertexKey code1097)) = true := Eq.refl true

private theorem verticesChecked1097 : (letI := codeOrder code1097; vertexVector code1097.Vertex) = vertices1097 :=
  vertexVector_of_increasing code1097 vertices1097 increasing1097

private theorem edgesChecked1097 : ((orderedEdges code1097) == edges1097) = true := Eq.refl true

private theorem adjRaw1097 : ((predecessorsFrom code1097 vertices1097 edges1097).toList == adj1097.toList) = true := Eq.refl true

private theorem adjChecked1097 : (letI := codeOrder code1097; indexedPredecessors code1097.graph) = adj1097 := by
  rw [← predecessorsFrom_eq, verticesChecked1097, beq_iff_eq.mp edgesChecked1097]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1097)

private theorem serial1097 : serialCode code1097 = [18, 288, 305, 562, 564] := Eq.refl [18, 288, 305, 562, 564]

private theorem decoded1097 : decodeKey 4 [18, 288, 305, 562, 564] = some code1097 := by
  rw [← serial1097]
  exact decodeKey_serial code1097 (by decide) (by decide +kernel)

private def code1098 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 3, 3].get⟩

private def adj1098 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 10], [6, 9, 12], [2, 5], [4, 8], [7, 9], [5, 8], [4, 11], [10, 12], [5, 11]]

private def witness1098 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1098 : Vector Nat 13 := #v[0, 22, 62, 40, 45, 33, 26, 16, 8, 10, 16, 8, 10]

private theorem bfs1098 : bfsCheck 13 (adjData adj1098) (witnessData witness1098) = true := Eq.refl true

private theorem scores1098 : scoresCheck 13 2 (witnessData witness1098) scaled1098.toList = true := Eq.refl true

private theorem margin1098 : marginCheck 13 (adjData adj1098) scaled1098.toList = true := Eq.refl true

private def vertices1098 : Vector code1098.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1098.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1098.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1098.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1098.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1098.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1098.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1098.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1098.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1098.extra 4))⟩]

private def edges1098 : List (code1098.Vertex × code1098.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1098.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1098.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1098.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1098.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1098.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1098.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1098.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1098.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1098.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1098.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1098.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1098.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1098.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1098.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1098.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1098.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1098.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1098.extra 4))⟩, Sum.inl 3)]

private theorem increasing1098 : MostafaCompact.increasing (vertices1098.toList.map (vertexKey code1098)) = true := Eq.refl true

private theorem verticesChecked1098 : (letI := codeOrder code1098; vertexVector code1098.Vertex) = vertices1098 :=
  vertexVector_of_increasing code1098 vertices1098 increasing1098

private theorem edgesChecked1098 : ((orderedEdges code1098) == edges1098) = true := Eq.refl true

private theorem adjRaw1098 : ((predecessorsFrom code1098 vertices1098 edges1098).toList == adj1098.toList) = true := Eq.refl true

private theorem adjChecked1098 : (letI := codeOrder code1098; indexedPredecessors code1098.graph) = adj1098 := by
  rw [← predecessorsFrom_eq, verticesChecked1098, beq_iff_eq.mp edgesChecked1098]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1098)

private theorem serial1098 : serialCode code1098 = [18, 288, 305, 563, 563] := Eq.refl [18, 288, 305, 563, 563]

private theorem decoded1098 : decodeKey 4 [18, 288, 305, 563, 563] = some code1098 := by
  rw [← serial1098]
  exact decodeKey_serial code1098 (by decide) (by decide +kernel)

private def code1099 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 0, 5].get⟩

private def adj1099 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 7, 12], [2, 7], [5, 6], [4, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1099 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1099 : Vector Nat 13 := #v[0, 22, 61, 40, 63, 39, 8, 7, 27, 15, 6, 9, 21]

private theorem bfs1099 : bfsCheck 13 (adjData adj1099) (witnessData witness1099) = true := Eq.refl true

private theorem scores1099 : scoresCheck 13 2 (witnessData witness1099) scaled1099.toList = true := Eq.refl true

private theorem margin1099 : marginCheck 13 (adjData adj1099) scaled1099.toList = true := Eq.refl true

private def vertices1099 : Vector code1099.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1099.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1099.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1099.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1099.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1099.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1099.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1099.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1099.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1099.extra 4))⟩]

private def edges1099 : List (code1099.Vertex × code1099.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1099.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1099.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1099.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1099.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1099.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1099.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1099.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1099.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1099.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1099.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1099.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1099.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1099.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1099.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1099.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1099.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1099.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1099.extra 4))⟩, Sum.inl 3)]

private theorem increasing1099 : MostafaCompact.increasing (vertices1099.toList.map (vertexKey code1099)) = true := Eq.refl true

private theorem verticesChecked1099 : (letI := codeOrder code1099; vertexVector code1099.Vertex) = vertices1099 :=
  vertexVector_of_increasing code1099 vertices1099 increasing1099

private theorem edgesChecked1099 : ((orderedEdges code1099) == edges1099) = true := Eq.refl true

private theorem adjRaw1099 : ((predecessorsFrom code1099 vertices1099 edges1099).toList == adj1099.toList) = true := Eq.refl true

private theorem adjChecked1099 : (letI := codeOrder code1099; indexedPredecessors code1099.graph) = adj1099 := by
  rw [← predecessorsFrom_eq, verticesChecked1099, beq_iff_eq.mp edgesChecked1099]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1099)

private theorem serial1099 : serialCode code1099 = [18, 288, 306, 560, 565] := Eq.refl [18, 288, 306, 560, 565]

private theorem decoded1099 : decodeKey 4 [18, 288, 306, 560, 565] = some code1099 := by
  rw [← serial1099]
  exact decodeKey_serial code1099 (by decide) (by decide +kernel)

private def code1100 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 1, 4].get⟩

private def adj1100 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [7, 8, 12], [2, 7], [5, 6], [4, 5], [4, 10], [9, 11], [10, 12], [5, 11]]

private def witness1100 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1100 : Vector Nat 13 := #v[0, 22, 63, 40, 53, 29, 18, 15, 16, 24, 14, 8, 12]

private theorem bfs1100 : bfsCheck 13 (adjData adj1100) (witnessData witness1100) = true := Eq.refl true

private theorem scores1100 : scoresCheck 13 2 (witnessData witness1100) scaled1100.toList = true := Eq.refl true

private theorem margin1100 : marginCheck 13 (adjData adj1100) scaled1100.toList = true := Eq.refl true

private def vertices1100 : Vector code1100.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1100.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1100.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1100.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1100.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1100.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1100.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1100.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1100.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1100.extra 4))⟩]

private def edges1100 : List (code1100.Vertex × code1100.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1100.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1100.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1100.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1100.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1100.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1100.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1100.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1100.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1100.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1100.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1100.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1100.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1100.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1100.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1100.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1100.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1100.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1100.extra 4))⟩, Sum.inl 3)]

private theorem increasing1100 : MostafaCompact.increasing (vertices1100.toList.map (vertexKey code1100)) = true := Eq.refl true

private theorem verticesChecked1100 : (letI := codeOrder code1100; vertexVector code1100.Vertex) = vertices1100 :=
  vertexVector_of_increasing code1100 vertices1100 increasing1100

private theorem edgesChecked1100 : ((orderedEdges code1100) == edges1100) = true := Eq.refl true

private theorem adjRaw1100 : ((predecessorsFrom code1100 vertices1100 edges1100).toList == adj1100.toList) = true := Eq.refl true

private theorem adjChecked1100 : (letI := codeOrder code1100; indexedPredecessors code1100.graph) = adj1100 := by
  rw [← predecessorsFrom_eq, verticesChecked1100, beq_iff_eq.mp edgesChecked1100]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1100)

private theorem serial1100 : serialCode code1100 = [18, 288, 306, 561, 564] := Eq.refl [18, 288, 306, 561, 564]

private theorem decoded1100 : decodeKey 4 [18, 288, 306, 561, 564] = some code1100 := by
  rw [← serial1100]
  exact decodeKey_serial code1100 (by decide) (by decide +kernel)

private def code1101 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 2, 3].get⟩

private def adj1101 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 10], [7, 9, 12], [2, 7], [5, 6], [4, 9], [5, 8], [4, 11], [10, 12], [5, 11]]

private def witness1101 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1101 : Vector Nat 13 := #v[0, 22, 64, 40, 48, 24, 23, 19, 14, 8, 19, 11, 10]

private theorem bfs1101 : bfsCheck 13 (adjData adj1101) (witnessData witness1101) = true := Eq.refl true

private theorem scores1101 : scoresCheck 13 2 (witnessData witness1101) scaled1101.toList = true := Eq.refl true

private theorem margin1101 : marginCheck 13 (adjData adj1101) scaled1101.toList = true := Eq.refl true

private def vertices1101 : Vector code1101.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1101.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1101.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1101.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1101.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1101.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1101.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1101.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1101.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1101.extra 4))⟩]

private def edges1101 : List (code1101.Vertex × code1101.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1101.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1101.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1101.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1101.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1101.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1101.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1101.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1101.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1101.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1101.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1101.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1101.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1101.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1101.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1101.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1101.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1101.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1101.extra 4))⟩, Sum.inl 3)]

private theorem increasing1101 : MostafaCompact.increasing (vertices1101.toList.map (vertexKey code1101)) = true := Eq.refl true

private theorem verticesChecked1101 : (letI := codeOrder code1101; vertexVector code1101.Vertex) = vertices1101 :=
  vertexVector_of_increasing code1101 vertices1101 increasing1101

private theorem edgesChecked1101 : ((orderedEdges code1101) == edges1101) = true := Eq.refl true

private theorem adjRaw1101 : ((predecessorsFrom code1101 vertices1101 edges1101).toList == adj1101.toList) = true := Eq.refl true

private theorem adjChecked1101 : (letI := codeOrder code1101; indexedPredecessors code1101.graph) = adj1101 := by
  rw [← predecessorsFrom_eq, verticesChecked1101, beq_iff_eq.mp edgesChecked1101]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1101)

private theorem serial1101 : serialCode code1101 = [18, 288, 306, 562, 563] := Eq.refl [18, 288, 306, 562, 563]

private theorem decoded1101 : decodeKey 4 [18, 288, 306, 562, 563] = some code1101 := by
  rw [← serial1101]
  exact decodeKey_serial code1101 (by decide) (by decide +kernel)

private def code1102 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 0, 4].get⟩

private def adj1102 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 8, 12], [2, 7], [6, 8], [5, 7], [4, 10], [9, 11], [10, 12], [5, 11]]

private def witness1102 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (4, 1), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1102 : Vector Nat 13 := #v[0, 66, 198, 120, 185, 122, 44, 26, 36, 63, 26, 17, 45]

private theorem bfs1102 : bfsCheck 13 (adjData adj1102) (witnessData witness1102) = true := Eq.refl true

private theorem scores1102 : scoresCheck 13 6 (witnessData witness1102) scaled1102.toList = true := Eq.refl true

private theorem margin1102 : marginCheck 13 (adjData adj1102) scaled1102.toList = true := Eq.refl true

private def vertices1102 : Vector code1102.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1102.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1102.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1102.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1102.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1102.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1102.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1102.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1102.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1102.extra 4))⟩]

private def edges1102 : List (code1102.Vertex × code1102.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1102.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1102.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1102.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1102.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1102.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1102.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1102.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1102.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1102.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1102.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1102.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1102.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1102.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1102.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1102.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1102.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1102.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1102.extra 4))⟩, Sum.inl 3)]

private theorem increasing1102 : MostafaCompact.increasing (vertices1102.toList.map (vertexKey code1102)) = true := Eq.refl true

private theorem verticesChecked1102 : (letI := codeOrder code1102; vertexVector code1102.Vertex) = vertices1102 :=
  vertexVector_of_increasing code1102 vertices1102 increasing1102

private theorem edgesChecked1102 : ((orderedEdges code1102) == edges1102) = true := Eq.refl true

private theorem adjRaw1102 : ((predecessorsFrom code1102 vertices1102 edges1102).toList == adj1102.toList) = true := Eq.refl true

private theorem adjChecked1102 : (letI := codeOrder code1102; indexedPredecessors code1102.graph) = adj1102 := by
  rw [← predecessorsFrom_eq, verticesChecked1102, beq_iff_eq.mp edgesChecked1102]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1102)

private theorem serial1102 : serialCode code1102 = [18, 288, 307, 560, 564] := Eq.refl [18, 288, 307, 560, 564]

private theorem decoded1102 : decodeKey 4 [18, 288, 307, 560, 564] = some code1102 := by
  rw [← serial1102]
  exact decodeKey_serial code1102 (by decide) (by decide +kernel)

private def code1103 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 1, 3].get⟩

private def adj1103 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 10], [8, 9, 12], [2, 7], [6, 8], [5, 7], [4, 5], [4, 11], [10, 12], [5, 11]]

private def witness1103 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1103 : Vector Nat 13 := #v[0, 22, 66, 40, 53, 26, 20, 14, 12, 19, 18, 9, 9]

private theorem bfs1103 : bfsCheck 13 (adjData adj1103) (witnessData witness1103) = true := Eq.refl true

private theorem scores1103 : scoresCheck 13 2 (witnessData witness1103) scaled1103.toList = true := Eq.refl true

private theorem margin1103 : marginCheck 13 (adjData adj1103) scaled1103.toList = true := Eq.refl true

private def vertices1103 : Vector code1103.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1103.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1103.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1103.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1103.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1103.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1103.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1103.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1103.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1103.extra 4))⟩]

private def edges1103 : List (code1103.Vertex × code1103.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1103.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1103.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1103.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1103.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1103.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1103.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1103.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1103.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1103.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1103.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1103.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1103.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1103.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1103.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1103.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1103.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1103.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1103.extra 4))⟩, Sum.inl 3)]

private theorem increasing1103 : MostafaCompact.increasing (vertices1103.toList.map (vertexKey code1103)) = true := Eq.refl true

private theorem verticesChecked1103 : (letI := codeOrder code1103; vertexVector code1103.Vertex) = vertices1103 :=
  vertexVector_of_increasing code1103 vertices1103 increasing1103

private theorem edgesChecked1103 : ((orderedEdges code1103) == edges1103) = true := Eq.refl true

private theorem adjRaw1103 : ((predecessorsFrom code1103 vertices1103 edges1103).toList == adj1103.toList) = true := Eq.refl true

private theorem adjChecked1103 : (letI := codeOrder code1103; indexedPredecessors code1103.graph) = adj1103 := by
  rw [← predecessorsFrom_eq, verticesChecked1103, beq_iff_eq.mp edgesChecked1103]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1103)

private theorem serial1103 : serialCode code1103 = [18, 288, 307, 561, 563] := Eq.refl [18, 288, 307, 561, 563]

private theorem decoded1103 : decodeKey 4 [18, 288, 307, 561, 563] = some code1103 := by
  rw [← serial1103]
  exact decodeKey_serial code1103 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1092).take 12 = [[18, 288, 304, 561, 566], [18, 288, 304, 562, 565], [18, 288, 304, 563, 564], [18, 288, 305, 560, 566], [18, 288, 305, 561, 565], [18, 288, 305, 562, 564], [18, 288, 305, 563, 563], [18, 288, 306, 560, 565], [18, 288, 306, 561, 564], [18, 288, 306, 562, 563], [18, 288, 307, 560, 564], [18, 288, 307, 561, 563]] :=
  Eq.refl [[18, 288, 304, 561, 566], [18, 288, 304, 562, 565], [18, 288, 304, 563, 564], [18, 288, 305, 560, 566], [18, 288, 305, 561, 565], [18, 288, 305, 562, 564], [18, 288, 305, 563, 563], [18, 288, 306, 560, 565], [18, 288, 306, 561, 564], [18, 288, 306, 562, 563], [18, 288, 307, 560, 564], [18, 288, 307, 561, 563]]

theorem slice1092 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1092 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1092 (MostafaFinal.strict_of_compact code1092 adj1092 witness1092
    scaled1092 2 adjChecked1092.symm bfs1092 scores1092 margin1092)
  (scoresOn_cons decoded1093 (MostafaFinal.strict_of_compact code1093 adj1093 witness1093
    scaled1093 2 adjChecked1093.symm bfs1093 scores1093 margin1093)
  (scoresOn_cons decoded1094 (MostafaFinal.strict_of_compact code1094 adj1094 witness1094
    scaled1094 2 adjChecked1094.symm bfs1094 scores1094 margin1094)
  (scoresOn_cons decoded1095 (MostafaFinal.strict_of_compact code1095 adj1095 witness1095
    scaled1095 6 adjChecked1095.symm bfs1095 scores1095 margin1095)
  (scoresOn_cons decoded1096 (MostafaFinal.strict_of_compact code1096 adj1096 witness1096
    scaled1096 2 adjChecked1096.symm bfs1096 scores1096 margin1096)
  (scoresOn_cons decoded1097 (MostafaFinal.strict_of_compact code1097 adj1097 witness1097
    scaled1097 6 adjChecked1097.symm bfs1097 scores1097 margin1097)
  (scoresOn_cons decoded1098 (MostafaFinal.strict_of_compact code1098 adj1098 witness1098
    scaled1098 2 adjChecked1098.symm bfs1098 scores1098 margin1098)
  (scoresOn_cons decoded1099 (MostafaFinal.strict_of_compact code1099 adj1099 witness1099
    scaled1099 2 adjChecked1099.symm bfs1099 scores1099 margin1099)
  (scoresOn_cons decoded1100 (MostafaFinal.strict_of_compact code1100 adj1100 witness1100
    scaled1100 2 adjChecked1100.symm bfs1100 scores1100 margin1100)
  (scoresOn_cons decoded1101 (MostafaFinal.strict_of_compact code1101 adj1101 witness1101
    scaled1101 2 adjChecked1101.symm bfs1101 scores1101 margin1101)
  (scoresOn_cons decoded1102 (MostafaFinal.strict_of_compact code1102 adj1102 witness1102
    scaled1102 6 adjChecked1102.symm bfs1102 scores1102 margin1102)
  (scoresOn_cons decoded1103 (MostafaFinal.strict_of_compact code1103 adj1103 witness1103
    scaled1103 2 adjChecked1103.symm bfs1103 scores1103 margin1103)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1092N12Extra
