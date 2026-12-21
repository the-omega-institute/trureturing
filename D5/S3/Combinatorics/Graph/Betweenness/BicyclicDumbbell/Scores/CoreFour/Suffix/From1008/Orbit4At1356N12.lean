/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1356N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1356 through 1367. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1356N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1356 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 3, 1, 2].get⟩

private def adj1356 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 11, 12], [2, 7], [10, 11, 13], [4, 5], [2, 9], [8, 10], [6, 9], [4, 6], [4, 13], [6, 12]]

private def witness1356 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1356 : Vector Nat 14 := #v[0, 24, 73, 44, 41, 43, 29, 41, 34, 31, 29, 12, 10, 7]

private theorem bfs1356 : bfsCheck 14 (adjData adj1356) (witnessData witness1356) = true := Eq.refl true

private theorem scores1356 : scoresCheck 14 2 (witnessData witness1356) scaled1356.toList = true := Eq.refl true

private theorem margin1356 : marginCheck 14 (adjData adj1356) scaled1356.toList = true := Eq.refl true

private def vertices1356 : Vector code1356.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1356.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1356.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1356.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1356.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1356.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1356.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1356.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1356.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1356.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1356.extra 4))⟩]

private def edges1356 : List (code1356.Vertex × code1356.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1356.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1356.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1356.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1356.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1356.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1356.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1356.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1356.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1356.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1356.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1356.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1356.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1356.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1356.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1356.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1356.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1356.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1356.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1356.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1356.extra 4))⟩, Sum.inl 3)]

private theorem increasing1356 : MostafaCompact.increasing (vertices1356.toList.map (vertexKey code1356)) = true := Eq.refl true

private theorem verticesChecked1356 : (letI := codeOrder code1356; vertexVector code1356.Vertex) = vertices1356 :=
  vertexVector_of_increasing code1356 vertices1356 increasing1356

private theorem edgesChecked1356 : ((orderedEdges code1356) == edges1356) = true := Eq.refl true

private theorem adjRaw1356 : ((predecessorsFrom code1356 vertices1356 edges1356).toList == adj1356.toList) = true := Eq.refl true

private theorem adjChecked1356 : (letI := codeOrder code1356; indexedPredecessors code1356.graph) = adj1356 := by
  rw [← predecessorsFrom_eq, verticesChecked1356, beq_iff_eq.mp edgesChecked1356]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1356)

private theorem serial1356 : serialCode code1356 = [18, 290, 307, 561, 562] := Eq.refl [18, 290, 307, 561, 562]

private theorem decoded1356 : decodeKey 4 [18, 290, 307, 561, 562] = some code1356 := by
  rw [← serial1356]
  exact decodeKey_serial code1356 (by decide) (by decide +kernel)

private def code1357 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 4, 0, 2].get⟩

private def adj1357 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 12], [2, 7], [4, 11, 13], [4, 5], [2, 9], [8, 10], [9, 11], [6, 10], [4, 13], [6, 12]]

private def witness1357 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (4, 2), (1, 1), (3, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1357 : Vector Nat 14 := #v[0, 24, 74, 44, 48, 48, 33, 46, 30, 26, 24, 22, 7, 4]

private theorem bfs1357 : bfsCheck 14 (adjData adj1357) (witnessData witness1357) = true := Eq.refl true

private theorem scores1357 : scoresCheck 14 2 (witnessData witness1357) scaled1357.toList = true := Eq.refl true

private theorem margin1357 : marginCheck 14 (adjData adj1357) scaled1357.toList = true := Eq.refl true

private def vertices1357 : Vector code1357.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1357.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1357.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1357.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1357.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1357.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1357.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1357.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1357.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1357.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1357.extra 4))⟩]

private def edges1357 : List (code1357.Vertex × code1357.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1357.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1357.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1357.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1357.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1357.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1357.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1357.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1357.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1357.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1357.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1357.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1357.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1357.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1357.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1357.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1357.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1357.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1357.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1357.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1357.extra 4))⟩, Sum.inl 3)]

private theorem increasing1357 : MostafaCompact.increasing (vertices1357.toList.map (vertexKey code1357)) = true := Eq.refl true

private theorem verticesChecked1357 : (letI := codeOrder code1357; vertexVector code1357.Vertex) = vertices1357 :=
  vertexVector_of_increasing code1357 vertices1357 increasing1357

private theorem edgesChecked1357 : ((orderedEdges code1357) == edges1357) = true := Eq.refl true

private theorem adjRaw1357 : ((predecessorsFrom code1357 vertices1357 edges1357).toList == adj1357.toList) = true := Eq.refl true

private theorem adjChecked1357 : (letI := codeOrder code1357; indexedPredecessors code1357.graph) = adj1357 := by
  rw [← predecessorsFrom_eq, verticesChecked1357, beq_iff_eq.mp edgesChecked1357]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1357)

private theorem serial1357 : serialCode code1357 = [18, 290, 308, 560, 562] := Eq.refl [18, 290, 308, 560, 562]

private theorem decoded1357 : decodeKey 4 [18, 290, 308, 560, 562] = some code1357 := by
  rw [← serial1357]
  exact decodeKey_serial code1357 (by decide) (by decide +kernel)

private def code1358 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 4, 1, 1].get⟩

private def adj1358 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 12, 13], [2, 7], [11, 12, 13], [4, 5], [2, 9], [8, 10], [9, 11], [6, 10], [4, 6], [4, 6]]

private def witness1358 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (8, 3), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (7, 3), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (5, 3), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (6, 3), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (5, 3), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(8, 3), (7, 3), (5, 3), (6, 3), (2, 2), (4, 2), (0, 1), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 3), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (4, 1), (2, 1), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 2), (5, 3), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1358 : Vector Nat 14 := #v[0, 72, 228, 132, 123, 140, 75, 130, 104, 90, 80, 70, 32, 32]

private theorem bfs1358 : bfsCheck 14 (adjData adj1358) (witnessData witness1358) = true := Eq.refl true

private theorem scores1358 : scoresCheck 14 6 (witnessData witness1358) scaled1358.toList = true := Eq.refl true

private theorem margin1358 : marginCheck 14 (adjData adj1358) scaled1358.toList = true := Eq.refl true

private def vertices1358 : Vector code1358.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1358.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1358.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1358.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1358.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1358.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1358.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1358.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1358.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1358.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1358.extra 4))⟩]

private def edges1358 : List (code1358.Vertex × code1358.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1358.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1358.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1358.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1358.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1358.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1358.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1358.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1358.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1358.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1358.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1358.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1358.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1358.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1358.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1358.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1358.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1358.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1358.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1358.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1358.extra 4))⟩, Sum.inl 3)]

private theorem increasing1358 : MostafaCompact.increasing (vertices1358.toList.map (vertexKey code1358)) = true := Eq.refl true

private theorem verticesChecked1358 : (letI := codeOrder code1358; vertexVector code1358.Vertex) = vertices1358 :=
  vertexVector_of_increasing code1358 vertices1358 increasing1358

private theorem edgesChecked1358 : ((orderedEdges code1358) == edges1358) = true := Eq.refl true

private theorem adjRaw1358 : ((predecessorsFrom code1358 vertices1358 edges1358).toList == adj1358.toList) = true := Eq.refl true

private theorem adjChecked1358 : (letI := codeOrder code1358; indexedPredecessors code1358.graph) = adj1358 := by
  rw [← predecessorsFrom_eq, verticesChecked1358, beq_iff_eq.mp edgesChecked1358]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1358)

private theorem serial1358 : serialCode code1358 = [18, 290, 308, 561, 561] := Eq.refl [18, 290, 308, 561, 561]

private theorem decoded1358 : decodeKey 4 [18, 290, 308, 561, 561] = some code1358 := by
  rw [← serial1358]
  exact decodeKey_serial code1358 (by decide) (by decide +kernel)

private def code1359 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 3, 3, 0, 2].get⟩

private def adj1359 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 9], [1, 2], [6, 8, 12], [2, 7], [4, 11, 13], [5, 8], [4, 7], [2, 10], [9, 11], [6, 10], [4, 13], [6, 12]]

private def witness1359 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (4, 1), (7, 1), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 2), (5, 2), (1, 1), (4, 2), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1359 : Vector Nat 14 := #v[0, 24, 72, 44, 36, 38, 36, 36, 34, 38, 36, 34, 4, 4]

private theorem bfs1359 : bfsCheck 14 (adjData adj1359) (witnessData witness1359) = true := Eq.refl true

private theorem scores1359 : scoresCheck 14 2 (witnessData witness1359) scaled1359.toList = true := Eq.refl true

private theorem margin1359 : marginCheck 14 (adjData adj1359) scaled1359.toList = true := Eq.refl true

private def vertices1359 : Vector code1359.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1359.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1359.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1359.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1359.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1359.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1359.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1359.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1359.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1359.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1359.extra 4))⟩]

private def edges1359 : List (code1359.Vertex × code1359.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1359.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1359.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1359.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1359.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1359.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1359.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1359.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1359.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1359.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1359.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1359.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1359.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1359.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1359.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1359.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1359.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1359.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1359.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1359.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1359.extra 4))⟩, Sum.inl 3)]

private theorem increasing1359 : MostafaCompact.increasing (vertices1359.toList.map (vertexKey code1359)) = true := Eq.refl true

private theorem verticesChecked1359 : (letI := codeOrder code1359; vertexVector code1359.Vertex) = vertices1359 :=
  vertexVector_of_increasing code1359 vertices1359 increasing1359

private theorem edgesChecked1359 : ((orderedEdges code1359) == edges1359) = true := Eq.refl true

private theorem adjRaw1359 : ((predecessorsFrom code1359 vertices1359 edges1359).toList == adj1359.toList) = true := Eq.refl true

private theorem adjChecked1359 : (letI := codeOrder code1359; indexedPredecessors code1359.graph) = adj1359 := by
  rw [← predecessorsFrom_eq, verticesChecked1359, beq_iff_eq.mp edgesChecked1359]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1359)

private theorem serial1359 : serialCode code1359 = [18, 291, 307, 560, 562] := Eq.refl [18, 291, 307, 560, 562]

private theorem decoded1359 : decodeKey 4 [18, 291, 307, 560, 562] = some code1359 := by
  rw [← serial1359]
  exact decodeKey_serial code1359 (by decide) (by decide +kernel)

private def code1360 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 3, 3, 1, 1].get⟩

private def adj1360 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 9], [1, 2], [8, 12, 13], [2, 7], [11, 12, 13], [5, 8], [4, 7], [2, 10], [9, 11], [6, 10], [4, 6], [4, 6]]

private def witness1360 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (4, 1), (7, 1), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1), (8, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 2), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (6, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (5, 3), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 3), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 2), (5, 3), (0, 1), (4, 2), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (4, 1), (5, 3), (4, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 3), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 3), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (4, 1), (1, 1), (5, 3), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1360 : Vector Nat 14 := #v[0, 72, 224, 132, 93, 120, 93, 110, 100, 120, 110, 100, 26, 26]

private theorem bfs1360 : bfsCheck 14 (adjData adj1360) (witnessData witness1360) = true := Eq.refl true

private theorem scores1360 : scoresCheck 14 6 (witnessData witness1360) scaled1360.toList = true := Eq.refl true

private theorem margin1360 : marginCheck 14 (adjData adj1360) scaled1360.toList = true := Eq.refl true

private def vertices1360 : Vector code1360.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1360.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1360.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1360.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1360.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1360.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1360.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1360.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1360.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1360.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1360.extra 4))⟩]

private def edges1360 : List (code1360.Vertex × code1360.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1360.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1360.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1360.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1360.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1360.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1360.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1360.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1360.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1360.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1360.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1360.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1360.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1360.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1360.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1360.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1360.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1360.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1360.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1360.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1360.extra 4))⟩, Sum.inl 3)]

private theorem increasing1360 : MostafaCompact.increasing (vertices1360.toList.map (vertexKey code1360)) = true := Eq.refl true

private theorem verticesChecked1360 : (letI := codeOrder code1360; vertexVector code1360.Vertex) = vertices1360 :=
  vertexVector_of_increasing code1360 vertices1360 increasing1360

private theorem edgesChecked1360 : ((orderedEdges code1360) == edges1360) = true := Eq.refl true

private theorem adjRaw1360 : ((predecessorsFrom code1360 vertices1360 edges1360).toList == adj1360.toList) = true := Eq.refl true

private theorem adjChecked1360 : (letI := codeOrder code1360; indexedPredecessors code1360.graph) = adj1360 := by
  rw [← predecessorsFrom_eq, verticesChecked1360, beq_iff_eq.mp edgesChecked1360]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1360)

private theorem serial1360 : serialCode code1360 = [18, 291, 307, 561, 561] := Eq.refl [18, 291, 307, 561, 561]

private theorem decoded1360 : decodeKey 4 [18, 291, 307, 561, 561] = some code1360 := by
  rw [← serial1360]
  exact decodeKey_serial code1360 (by decide) (by decide +kernel)

private def code1361 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 0, 7].get⟩

private def adj1361 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 5, 7], [2, 4, 13], [2, 3], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1361 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 1), (4, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1361 : Vector Nat 14 := #v[0, 24, 72, 44, 47, 47, 60, 37, 27, 17, 12, 17, 27, 37]

private theorem bfs1361 : bfsCheck 14 (adjData adj1361) (witnessData witness1361) = true := Eq.refl true

private theorem scores1361 : scoresCheck 14 2 (witnessData witness1361) scaled1361.toList = true := Eq.refl true

private theorem margin1361 : marginCheck 14 (adjData adj1361) scaled1361.toList = true := Eq.refl true

private def vertices1361 : Vector code1361.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1361.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1361.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1361.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1361.extra 4))⟩]

private def edges1361 : List (code1361.Vertex × code1361.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1361.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1361.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1361.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1361.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1361.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1361.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1361.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1361.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1361.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1361.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1361.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1361.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1361.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1361.extra 4))⟩, Sum.inl 3)]

private theorem increasing1361 : MostafaCompact.increasing (vertices1361.toList.map (vertexKey code1361)) = true := Eq.refl true

private theorem verticesChecked1361 : (letI := codeOrder code1361; vertexVector code1361.Vertex) = vertices1361 :=
  vertexVector_of_increasing code1361 vertices1361 increasing1361

private theorem edgesChecked1361 : ((orderedEdges code1361) == edges1361) = true := Eq.refl true

private theorem adjRaw1361 : ((predecessorsFrom code1361 vertices1361 edges1361).toList == adj1361.toList) = true := Eq.refl true

private theorem adjChecked1361 : (letI := codeOrder code1361; indexedPredecessors code1361.graph) = adj1361 := by
  rw [← predecessorsFrom_eq, verticesChecked1361, beq_iff_eq.mp edgesChecked1361]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1361)

private theorem serial1361 : serialCode code1361 = [19, 288, 304, 560, 567] := Eq.refl [19, 288, 304, 560, 567]

private theorem decoded1361 : decodeKey 4 [19, 288, 304, 560, 567] = some code1361 := by
  rw [← serial1361]
  exact decodeKey_serial code1361 (by decide) (by decide +kernel)

private def code1362 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 1, 6].get⟩

private def adj1362 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 8], [2, 7, 13], [2, 3], [4, 5], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1362 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (2, 1), (1, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1362 : Vector Nat 14 := #v[0, 24, 78, 44, 47, 47, 60, 6, 32, 22, 12, 12, 22, 32]

private theorem bfs1362 : bfsCheck 14 (adjData adj1362) (witnessData witness1362) = true := Eq.refl true

private theorem scores1362 : scoresCheck 14 2 (witnessData witness1362) scaled1362.toList = true := Eq.refl true

private theorem margin1362 : marginCheck 14 (adjData adj1362) scaled1362.toList = true := Eq.refl true

private def vertices1362 : Vector code1362.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1362.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1362.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1362.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1362.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1362.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1362.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1362.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1362.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1362.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1362.extra 4))⟩]

private def edges1362 : List (code1362.Vertex × code1362.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1362.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1362.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1362.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1362.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1362.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1362.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1362.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1362.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1362.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1362.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1362.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1362.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1362.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1362.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1362.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1362.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1362.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1362.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1362.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1362.extra 4))⟩, Sum.inl 3)]

private theorem increasing1362 : MostafaCompact.increasing (vertices1362.toList.map (vertexKey code1362)) = true := Eq.refl true

private theorem verticesChecked1362 : (letI := codeOrder code1362; vertexVector code1362.Vertex) = vertices1362 :=
  vertexVector_of_increasing code1362 vertices1362 increasing1362

private theorem edgesChecked1362 : ((orderedEdges code1362) == edges1362) = true := Eq.refl true

private theorem adjRaw1362 : ((predecessorsFrom code1362 vertices1362 edges1362).toList == adj1362.toList) = true := Eq.refl true

private theorem adjChecked1362 : (letI := codeOrder code1362; indexedPredecessors code1362.graph) = adj1362 := by
  rw [← predecessorsFrom_eq, verticesChecked1362, beq_iff_eq.mp edgesChecked1362]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1362)

private theorem serial1362 : serialCode code1362 = [19, 288, 304, 561, 566] := Eq.refl [19, 288, 304, 561, 566]

private theorem decoded1362 : decodeKey 4 [19, 288, 304, 561, 566] = some code1362 := by
  rw [← serial1362]
  exact decodeKey_serial code1362 (by decide) (by decide +kernel)

private def code1363 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 2, 5].get⟩

private def adj1363 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 9], [2, 8, 13], [2, 3], [4, 8], [5, 7], [4, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1363 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 2), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (3, 1), (5, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1363 : Vector Nat 14 := #v[0, 24, 81, 44, 49, 49, 60, 6, 6, 27, 15, 9, 15, 27]

private theorem bfs1363 : bfsCheck 14 (adjData adj1363) (witnessData witness1363) = true := Eq.refl true

private theorem scores1363 : scoresCheck 14 2 (witnessData witness1363) scaled1363.toList = true := Eq.refl true

private theorem margin1363 : marginCheck 14 (adjData adj1363) scaled1363.toList = true := Eq.refl true

private def vertices1363 : Vector code1363.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1363.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1363.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1363.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1363.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1363.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1363.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1363.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1363.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1363.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1363.extra 4))⟩]

private def edges1363 : List (code1363.Vertex × code1363.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1363.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1363.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1363.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1363.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1363.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1363.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1363.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1363.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1363.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1363.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1363.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1363.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1363.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1363.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1363.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1363.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1363.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1363.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1363.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1363.extra 4))⟩, Sum.inl 3)]

private theorem increasing1363 : MostafaCompact.increasing (vertices1363.toList.map (vertexKey code1363)) = true := Eq.refl true

private theorem verticesChecked1363 : (letI := codeOrder code1363; vertexVector code1363.Vertex) = vertices1363 :=
  vertexVector_of_increasing code1363 vertices1363 increasing1363

private theorem edgesChecked1363 : ((orderedEdges code1363) == edges1363) = true := Eq.refl true

private theorem adjRaw1363 : ((predecessorsFrom code1363 vertices1363 edges1363).toList == adj1363.toList) = true := Eq.refl true

private theorem adjChecked1363 : (letI := codeOrder code1363; indexedPredecessors code1363.graph) = adj1363 := by
  rw [← predecessorsFrom_eq, verticesChecked1363, beq_iff_eq.mp edgesChecked1363]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1363)

private theorem serial1363 : serialCode code1363 = [19, 288, 304, 562, 565] := Eq.refl [19, 288, 304, 562, 565]

private theorem decoded1363 : decodeKey 4 [19, 288, 304, 562, 565] = some code1363 := by
  rw [← serial1363]
  exact decodeKey_serial code1363 (by decide) (by decide +kernel)

private def code1364 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 3, 4].get⟩

private def adj1364 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 10], [2, 9, 13], [2, 3], [4, 8], [7, 9], [5, 8], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1364 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1364 : Vector Nat 14 := #v[0, 24, 82, 44, 51, 51, 60, 13, 6, 13, 20, 8, 8, 20]

private theorem bfs1364 : bfsCheck 14 (adjData adj1364) (witnessData witness1364) = true := Eq.refl true

private theorem scores1364 : scoresCheck 14 2 (witnessData witness1364) scaled1364.toList = true := Eq.refl true

private theorem margin1364 : marginCheck 14 (adjData adj1364) scaled1364.toList = true := Eq.refl true

private def vertices1364 : Vector code1364.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1364.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1364.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1364.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1364.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1364.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1364.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1364.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1364.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1364.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1364.extra 4))⟩]

private def edges1364 : List (code1364.Vertex × code1364.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1364.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1364.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1364.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1364.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1364.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1364.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1364.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1364.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1364.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1364.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1364.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1364.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1364.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1364.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1364.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1364.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1364.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1364.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1364.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1364.extra 4))⟩, Sum.inl 3)]

private theorem increasing1364 : MostafaCompact.increasing (vertices1364.toList.map (vertexKey code1364)) = true := Eq.refl true

private theorem verticesChecked1364 : (letI := codeOrder code1364; vertexVector code1364.Vertex) = vertices1364 :=
  vertexVector_of_increasing code1364 vertices1364 increasing1364

private theorem edgesChecked1364 : ((orderedEdges code1364) == edges1364) = true := Eq.refl true

private theorem adjRaw1364 : ((predecessorsFrom code1364 vertices1364 edges1364).toList == adj1364.toList) = true := Eq.refl true

private theorem adjChecked1364 : (letI := codeOrder code1364; indexedPredecessors code1364.graph) = adj1364 := by
  rw [← predecessorsFrom_eq, verticesChecked1364, beq_iff_eq.mp edgesChecked1364]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1364)

private theorem serial1364 : serialCode code1364 = [19, 288, 304, 563, 564] := Eq.refl [19, 288, 304, 563, 564]

private theorem decoded1364 : decodeKey 4 [19, 288, 304, 563, 564] = some code1364 := by
  rw [← serial1364]
  exact decodeKey_serial code1364 (by decide) (by decide +kernel)

private def code1365 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 0, 6].get⟩

private def adj1365 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 7, 13], [2, 3], [2, 5], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1365 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 3), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (0, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 2), (5, 1), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 3), (8, 3), (5, 3), (7, 3), (4, 2), (3, 1), (6, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (2, 1), (5, 2), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1365 : Vector Nat 14 := #v[0, 72, 227, 132, 198, 138, 180, 55, 107, 71, 37, 29, 55, 91]

private theorem bfs1365 : bfsCheck 14 (adjData adj1365) (witnessData witness1365) = true := Eq.refl true

private theorem scores1365 : scoresCheck 14 6 (witnessData witness1365) scaled1365.toList = true := Eq.refl true

private theorem margin1365 : marginCheck 14 (adjData adj1365) scaled1365.toList = true := Eq.refl true

private def vertices1365 : Vector code1365.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1365.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1365.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1365.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1365.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1365.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1365.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1365.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1365.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1365.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1365.extra 4))⟩]

private def edges1365 : List (code1365.Vertex × code1365.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1365.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1365.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1365.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1365.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1365.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1365.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1365.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1365.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1365.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1365.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1365.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1365.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1365.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1365.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1365.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1365.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1365.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1365.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1365.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1365.extra 4))⟩, Sum.inl 3)]

private theorem increasing1365 : MostafaCompact.increasing (vertices1365.toList.map (vertexKey code1365)) = true := Eq.refl true

private theorem verticesChecked1365 : (letI := codeOrder code1365; vertexVector code1365.Vertex) = vertices1365 :=
  vertexVector_of_increasing code1365 vertices1365 increasing1365

private theorem edgesChecked1365 : ((orderedEdges code1365) == edges1365) = true := Eq.refl true

private theorem adjRaw1365 : ((predecessorsFrom code1365 vertices1365 edges1365).toList == adj1365.toList) = true := Eq.refl true

private theorem adjChecked1365 : (letI := codeOrder code1365; indexedPredecessors code1365.graph) = adj1365 := by
  rw [← predecessorsFrom_eq, verticesChecked1365, beq_iff_eq.mp edgesChecked1365]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1365)

private theorem serial1365 : serialCode code1365 = [19, 288, 305, 560, 566] := Eq.refl [19, 288, 305, 560, 566]

private theorem decoded1365 : decodeKey 4 [19, 288, 305, 560, 566] = some code1365 := by
  rw [← serial1365]
  exact decodeKey_serial code1365 (by decide) (by decide +kernel)

private def code1366 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 1, 5].get⟩

private def adj1366 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [7, 8, 13], [2, 3], [2, 5], [4, 5], [4, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1366 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 2), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (3, 1), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 2), (2, 1), (5, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1366 : Vector Nat 14 := #v[0, 24, 78, 44, 53, 37, 60, 30, 9, 31, 19, 9, 11, 23]

private theorem bfs1366 : bfsCheck 14 (adjData adj1366) (witnessData witness1366) = true := Eq.refl true

private theorem scores1366 : scoresCheck 14 2 (witnessData witness1366) scaled1366.toList = true := Eq.refl true

private theorem margin1366 : marginCheck 14 (adjData adj1366) scaled1366.toList = true := Eq.refl true

private def vertices1366 : Vector code1366.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1366.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1366.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1366.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1366.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1366.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1366.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1366.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1366.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1366.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1366.extra 4))⟩]

private def edges1366 : List (code1366.Vertex × code1366.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1366.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1366.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1366.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1366.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1366.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1366.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1366.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1366.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1366.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1366.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1366.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1366.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1366.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1366.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1366.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1366.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1366.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1366.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1366.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1366.extra 4))⟩, Sum.inl 3)]

private theorem increasing1366 : MostafaCompact.increasing (vertices1366.toList.map (vertexKey code1366)) = true := Eq.refl true

private theorem verticesChecked1366 : (letI := codeOrder code1366; vertexVector code1366.Vertex) = vertices1366 :=
  vertexVector_of_increasing code1366 vertices1366 increasing1366

private theorem edgesChecked1366 : ((orderedEdges code1366) == edges1366) = true := Eq.refl true

private theorem adjRaw1366 : ((predecessorsFrom code1366 vertices1366 edges1366).toList == adj1366.toList) = true := Eq.refl true

private theorem adjChecked1366 : (letI := codeOrder code1366; indexedPredecessors code1366.graph) = adj1366 := by
  rw [← predecessorsFrom_eq, verticesChecked1366, beq_iff_eq.mp edgesChecked1366]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1366)

private theorem serial1366 : serialCode code1366 = [19, 288, 305, 561, 565] := Eq.refl [19, 288, 305, 561, 565]

private theorem decoded1366 : decodeKey 4 [19, 288, 305, 561, 565] = some code1366 := by
  rw [← serial1366]
  exact decodeKey_serial code1366 (by decide) (by decide +kernel)

private def code1367 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 2, 4].get⟩

private def adj1367 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 10], [7, 9, 13], [2, 3], [2, 5], [4, 9], [5, 8], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1367 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (4, 3), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (2, 1), (5, 2), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 3), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1367 : Vector Nat 14 := #v[0, 72, 241, 132, 160, 112, 180, 97, 37, 25, 74, 40, 28, 50]

private theorem bfs1367 : bfsCheck 14 (adjData adj1367) (witnessData witness1367) = true := Eq.refl true

private theorem scores1367 : scoresCheck 14 6 (witnessData witness1367) scaled1367.toList = true := Eq.refl true

private theorem margin1367 : marginCheck 14 (adjData adj1367) scaled1367.toList = true := Eq.refl true

private def vertices1367 : Vector code1367.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1367.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1367.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1367.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1367.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1367.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1367.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1367.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1367.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1367.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1367.extra 4))⟩]

private def edges1367 : List (code1367.Vertex × code1367.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1367.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1367.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1367.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1367.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1367.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1367.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1367.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1367.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1367.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1367.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1367.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1367.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1367.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1367.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1367.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1367.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1367.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1367.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1367.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1367.extra 4))⟩, Sum.inl 3)]

private theorem increasing1367 : MostafaCompact.increasing (vertices1367.toList.map (vertexKey code1367)) = true := Eq.refl true

private theorem verticesChecked1367 : (letI := codeOrder code1367; vertexVector code1367.Vertex) = vertices1367 :=
  vertexVector_of_increasing code1367 vertices1367 increasing1367

private theorem edgesChecked1367 : ((orderedEdges code1367) == edges1367) = true := Eq.refl true

private theorem adjRaw1367 : ((predecessorsFrom code1367 vertices1367 edges1367).toList == adj1367.toList) = true := Eq.refl true

private theorem adjChecked1367 : (letI := codeOrder code1367; indexedPredecessors code1367.graph) = adj1367 := by
  rw [← predecessorsFrom_eq, verticesChecked1367, beq_iff_eq.mp edgesChecked1367]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1367)

private theorem serial1367 : serialCode code1367 = [19, 288, 305, 562, 564] := Eq.refl [19, 288, 305, 562, 564]

private theorem decoded1367 : decodeKey 4 [19, 288, 305, 562, 564] = some code1367 := by
  rw [← serial1367]
  exact decodeKey_serial code1367 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1356).take 12 = [[18, 290, 307, 561, 562], [18, 290, 308, 560, 562], [18, 290, 308, 561, 561], [18, 291, 307, 560, 562], [18, 291, 307, 561, 561], [19, 288, 304, 560, 567], [19, 288, 304, 561, 566], [19, 288, 304, 562, 565], [19, 288, 304, 563, 564], [19, 288, 305, 560, 566], [19, 288, 305, 561, 565], [19, 288, 305, 562, 564]] :=
  Eq.refl [[18, 290, 307, 561, 562], [18, 290, 308, 560, 562], [18, 290, 308, 561, 561], [18, 291, 307, 560, 562], [18, 291, 307, 561, 561], [19, 288, 304, 560, 567], [19, 288, 304, 561, 566], [19, 288, 304, 562, 565], [19, 288, 304, 563, 564], [19, 288, 305, 560, 566], [19, 288, 305, 561, 565], [19, 288, 305, 562, 564]]

theorem slice1356 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1356 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1356 (MostafaFinal.strict_of_compact code1356 adj1356 witness1356
    scaled1356 2 adjChecked1356.symm bfs1356 scores1356 margin1356)
  (scoresOn_cons decoded1357 (MostafaFinal.strict_of_compact code1357 adj1357 witness1357
    scaled1357 2 adjChecked1357.symm bfs1357 scores1357 margin1357)
  (scoresOn_cons decoded1358 (MostafaFinal.strict_of_compact code1358 adj1358 witness1358
    scaled1358 6 adjChecked1358.symm bfs1358 scores1358 margin1358)
  (scoresOn_cons decoded1359 (MostafaFinal.strict_of_compact code1359 adj1359 witness1359
    scaled1359 2 adjChecked1359.symm bfs1359 scores1359 margin1359)
  (scoresOn_cons decoded1360 (MostafaFinal.strict_of_compact code1360 adj1360 witness1360
    scaled1360 6 adjChecked1360.symm bfs1360 scores1360 margin1360)
  (scoresOn_cons decoded1361 (MostafaFinal.strict_of_compact code1361 adj1361 witness1361
    scaled1361 2 adjChecked1361.symm bfs1361 scores1361 margin1361)
  (scoresOn_cons decoded1362 (MostafaFinal.strict_of_compact code1362 adj1362 witness1362
    scaled1362 2 adjChecked1362.symm bfs1362 scores1362 margin1362)
  (scoresOn_cons decoded1363 (MostafaFinal.strict_of_compact code1363 adj1363 witness1363
    scaled1363 2 adjChecked1363.symm bfs1363 scores1363 margin1363)
  (scoresOn_cons decoded1364 (MostafaFinal.strict_of_compact code1364 adj1364 witness1364
    scaled1364 2 adjChecked1364.symm bfs1364 scores1364 margin1364)
  (scoresOn_cons decoded1365 (MostafaFinal.strict_of_compact code1365 adj1365 witness1365
    scaled1365 6 adjChecked1365.symm bfs1365 scores1365 margin1365)
  (scoresOn_cons decoded1366 (MostafaFinal.strict_of_compact code1366 adj1366 witness1366
    scaled1366 2 adjChecked1366.symm bfs1366 scores1366 margin1366)
  (scoresOn_cons decoded1367 (MostafaFinal.strict_of_compact code1367 adj1367 witness1367
    scaled1367 6 adjChecked1367.symm bfs1367 scores1367 margin1367)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1356N12
