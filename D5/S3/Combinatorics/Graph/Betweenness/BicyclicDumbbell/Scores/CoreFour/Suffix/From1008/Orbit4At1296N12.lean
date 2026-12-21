/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1296N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1296 through 1307. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1296N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1296 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 2, 2].get⟩

private def adj1296 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 12], [2, 3], [9, 11, 13], [2, 7], [6, 8], [7, 9], [5, 8], [3, 11], [5, 10], [3, 13], [5, 12]]

private def witness1296 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 3), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 3), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 3), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 3), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(7, 3), (6, 3), (5, 3), (3, 2), (4, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 3), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (5, 3), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1296 : Vector Nat 14 := #v[0, 72, 190, 154, 140, 98, 88, 76, 74, 76, 55, 43, 55, 43]

private theorem bfs1296 : bfsCheck 14 (adjData adj1296) (witnessData witness1296) = true := Eq.refl true

private theorem scores1296 : scoresCheck 14 6 (witnessData witness1296) scaled1296.toList = true := Eq.refl true

private theorem margin1296 : marginCheck 14 (adjData adj1296) scaled1296.toList = true := Eq.refl true

private def vertices1296 : Vector code1296.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1296.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1296.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1296.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1296.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1296.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1296.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1296.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1296.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1296.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1296.extra 4))⟩]

private def edges1296 : List (code1296.Vertex × code1296.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1296.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1296.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1296.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1296.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1296.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1296.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1296.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1296.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1296.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1296.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1296.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1296.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1296.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1296.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1296.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1296.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1296.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1296.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1296.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1296.extra 4))⟩, Sum.inl 3)]

private theorem increasing1296 : MostafaCompact.increasing (vertices1296.toList.map (vertexKey code1296)) = true := Eq.refl true

private theorem verticesChecked1296 : (letI := codeOrder code1296; vertexVector code1296.Vertex) = vertices1296 :=
  vertexVector_of_increasing code1296 vertices1296 increasing1296

private theorem edgesChecked1296 : ((orderedEdges code1296) == edges1296) = true := Eq.refl true

private theorem adjRaw1296 : ((predecessorsFrom code1296 vertices1296 edges1296).toList == adj1296.toList) = true := Eq.refl true

private theorem adjChecked1296 : (letI := codeOrder code1296; indexedPredecessors code1296.graph) = adj1296 := by
  rw [← predecessorsFrom_eq, verticesChecked1296, beq_iff_eq.mp edgesChecked1296]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1296)

private theorem serial1296 : serialCode code1296 = [17, 289, 308, 562, 562] := Eq.refl [17, 289, 308, 562, 562]

private theorem decoded1296 : decodeKey 4 [17, 289, 308, 562, 562] = some code1296 := by
  rw [← serial1296]
  exact decodeKey_serial code1296 (by decide) (by decide +kernel)

private def code1297 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 5, 0, 3].get⟩

private def adj1297 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 11], [2, 3], [3, 10, 13], [2, 7], [6, 8], [7, 9], [8, 10], [5, 9], [3, 12], [11, 13], [5, 12]]

private def witness1297 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1297 : Vector Nat 14 := #v[0, 24, 65, 61, 51, 49, 27, 20, 19, 21, 27, 13, 2, 9]

private theorem bfs1297 : bfsCheck 14 (adjData adj1297) (witnessData witness1297) = true := Eq.refl true

private theorem scores1297 : scoresCheck 14 2 (witnessData witness1297) scaled1297.toList = true := Eq.refl true

private theorem margin1297 : marginCheck 14 (adjData adj1297) scaled1297.toList = true := Eq.refl true

private def vertices1297 : Vector code1297.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1297.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1297.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1297.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1297.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1297.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1297.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1297.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1297.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1297.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1297.extra 4))⟩]

private def edges1297 : List (code1297.Vertex × code1297.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1297.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1297.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1297.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1297.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1297.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1297.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1297.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1297.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1297.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1297.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1297.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1297.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1297.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1297.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1297.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1297.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1297.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1297.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1297.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1297.extra 4))⟩, Sum.inl 3)]

private theorem increasing1297 : MostafaCompact.increasing (vertices1297.toList.map (vertexKey code1297)) = true := Eq.refl true

private theorem verticesChecked1297 : (letI := codeOrder code1297; vertexVector code1297.Vertex) = vertices1297 :=
  vertexVector_of_increasing code1297 vertices1297 increasing1297

private theorem edgesChecked1297 : ((orderedEdges code1297) == edges1297) = true := Eq.refl true

private theorem adjRaw1297 : ((predecessorsFrom code1297 vertices1297 edges1297).toList == adj1297.toList) = true := Eq.refl true

private theorem adjChecked1297 : (letI := codeOrder code1297; indexedPredecessors code1297.graph) = adj1297 := by
  rw [← predecessorsFrom_eq, verticesChecked1297, beq_iff_eq.mp edgesChecked1297]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1297)

private theorem serial1297 : serialCode code1297 = [17, 289, 309, 560, 563] := Eq.refl [17, 289, 309, 560, 563]

private theorem decoded1297 : decodeKey 4 [17, 289, 309, 560, 563] = some code1297 := by
  rw [← serial1297]
  exact decodeKey_serial code1297 (by decide) (by decide +kernel)

private def code1298 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 5, 1, 2].get⟩

private def adj1298 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 12], [2, 3], [10, 11, 13], [2, 7], [6, 8], [7, 9], [8, 11], [3, 5], [5, 9], [3, 13], [5, 12]]

private def witness1298 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (7, 2), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1298 : Vector Nat 14 := #v[0, 24, 66, 50, 48, 34, 32, 26, 24, 24, 22, 26, 12, 8]

private theorem bfs1298 : bfsCheck 14 (adjData adj1298) (witnessData witness1298) = true := Eq.refl true

private theorem scores1298 : scoresCheck 14 2 (witnessData witness1298) scaled1298.toList = true := Eq.refl true

private theorem margin1298 : marginCheck 14 (adjData adj1298) scaled1298.toList = true := Eq.refl true

private def vertices1298 : Vector code1298.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1298.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1298.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1298.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1298.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1298.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1298.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1298.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1298.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1298.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1298.extra 4))⟩]

private def edges1298 : List (code1298.Vertex × code1298.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1298.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1298.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1298.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1298.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1298.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1298.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1298.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1298.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1298.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1298.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1298.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1298.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1298.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1298.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1298.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1298.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1298.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1298.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1298.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1298.extra 4))⟩, Sum.inl 3)]

private theorem increasing1298 : MostafaCompact.increasing (vertices1298.toList.map (vertexKey code1298)) = true := Eq.refl true

private theorem verticesChecked1298 : (letI := codeOrder code1298; vertexVector code1298.Vertex) = vertices1298 :=
  vertexVector_of_increasing code1298 vertices1298 increasing1298

private theorem edgesChecked1298 : ((orderedEdges code1298) == edges1298) = true := Eq.refl true

private theorem adjRaw1298 : ((predecessorsFrom code1298 vertices1298 edges1298).toList == adj1298.toList) = true := Eq.refl true

private theorem adjChecked1298 : (letI := codeOrder code1298; indexedPredecessors code1298.graph) = adj1298 := by
  rw [← predecessorsFrom_eq, verticesChecked1298, beq_iff_eq.mp edgesChecked1298]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1298)

private theorem serial1298 : serialCode code1298 = [17, 289, 309, 561, 562] := Eq.refl [17, 289, 309, 561, 562]

private theorem decoded1298 : decodeKey 4 [17, 289, 309, 561, 562] = some code1298 := by
  rw [← serial1298]
  exact decodeKey_serial code1298 (by decide) (by decide +kernel)

private def code1299 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 6, 0, 2].get⟩

private def adj1299 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 11], [2, 3], [3, 12, 13], [2, 7], [6, 8], [7, 9], [8, 10], [9, 13], [3, 12], [5, 11], [5, 10]]

private def witness1299 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (5, 1), (6, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 3), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 3), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled1299 : Vector Nat 14 := #v[0, 72, 204, 164, 150, 134, 102, 80, 68, 66, 72, 20, 14, 90]

private theorem bfs1299 : bfsCheck 14 (adjData adj1299) (witnessData witness1299) = true := Eq.refl true

private theorem scores1299 : scoresCheck 14 6 (witnessData witness1299) scaled1299.toList = true := Eq.refl true

private theorem margin1299 : marginCheck 14 (adjData adj1299) scaled1299.toList = true := Eq.refl true

private def vertices1299 : Vector code1299.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1299.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1299.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1299.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1299.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1299.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1299.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1299.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1299.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1299.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1299.extra 2))⟩]

private def edges1299 : List (code1299.Vertex × code1299.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1299.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1299.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1299.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1299.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1299.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1299.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1299.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1299.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1299.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1299.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1299.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1299.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1299.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1299.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1299.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1299.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1299.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1299.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1299.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1299.extra 4))⟩, Sum.inl 3)]

private theorem increasing1299 : MostafaCompact.increasing (vertices1299.toList.map (vertexKey code1299)) = true := Eq.refl true

private theorem verticesChecked1299 : (letI := codeOrder code1299; vertexVector code1299.Vertex) = vertices1299 :=
  vertexVector_of_increasing code1299 vertices1299 increasing1299

private theorem edgesChecked1299 : ((orderedEdges code1299) == edges1299) = true := Eq.refl true

private theorem adjRaw1299 : ((predecessorsFrom code1299 vertices1299 edges1299).toList == adj1299.toList) = true := Eq.refl true

private theorem adjChecked1299 : (letI := codeOrder code1299; indexedPredecessors code1299.graph) = adj1299 := by
  rw [← predecessorsFrom_eq, verticesChecked1299, beq_iff_eq.mp edgesChecked1299]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1299)

private theorem serial1299 : serialCode code1299 = [17, 289, 310, 560, 562] := Eq.refl [17, 289, 310, 560, 562]

private theorem decoded1299 : decodeKey 4 [17, 289, 310, 560, 562] = some code1299 := by
  rw [← serial1299]
  exact decodeKey_serial code1299 (by decide) (by decide +kernel)

private def code1300 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 6, 1, 1].get⟩

private def adj1300 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 12], [2, 3], [10, 12, 13], [2, 7], [6, 8], [7, 9], [8, 11], [3, 5], [9, 13], [3, 5], [5, 11]]

private def witness1300 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (7, 1), (5, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (4, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (3, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (5, 2), (2, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (5, 2), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 2), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled1300 : Vector Nat 14 := #v[0, 24, 68, 45, 46, 33, 38, 32, 28, 26, 14, 24, 14, 26]

private theorem bfs1300 : bfsCheck 14 (adjData adj1300) (witnessData witness1300) = true := Eq.refl true

private theorem scores1300 : scoresCheck 14 2 (witnessData witness1300) scaled1300.toList = true := Eq.refl true

private theorem margin1300 : marginCheck 14 (adjData adj1300) scaled1300.toList = true := Eq.refl true

private def vertices1300 : Vector code1300.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1300.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1300.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1300.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1300.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1300.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1300.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1300.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1300.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1300.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1300.extra 2))⟩]

private def edges1300 : List (code1300.Vertex × code1300.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1300.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1300.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1300.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1300.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1300.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1300.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1300.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1300.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1300.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1300.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1300.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1300.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1300.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1300.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1300.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1300.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1300.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1300.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1300.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1300.extra 4))⟩, Sum.inl 3)]

private theorem increasing1300 : MostafaCompact.increasing (vertices1300.toList.map (vertexKey code1300)) = true := Eq.refl true

private theorem verticesChecked1300 : (letI := codeOrder code1300; vertexVector code1300.Vertex) = vertices1300 :=
  vertexVector_of_increasing code1300 vertices1300 increasing1300

private theorem edgesChecked1300 : ((orderedEdges code1300) == edges1300) = true := Eq.refl true

private theorem adjRaw1300 : ((predecessorsFrom code1300 vertices1300 edges1300).toList == adj1300.toList) = true := Eq.refl true

private theorem adjChecked1300 : (letI := codeOrder code1300; indexedPredecessors code1300.graph) = adj1300 := by
  rw [← predecessorsFrom_eq, verticesChecked1300, beq_iff_eq.mp edgesChecked1300]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1300)

private theorem serial1300 : serialCode code1300 = [17, 289, 310, 561, 561] := Eq.refl [17, 289, 310, 561, 561]

private theorem decoded1300 : decodeKey 4 [17, 289, 310, 561, 561] = some code1300 := by
  rw [← serial1300]
  exact decodeKey_serial code1300 (by decide) (by decide +kernel)

private def code1301 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 0, 5].get⟩

private def adj1301 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 8, 13], [3, 4], [2, 8], [5, 7], [3, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1301 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1301 : Vector Nat 14 := #v[0, 24, 50, 55, 29, 55, 35, 29, 35, 27, 13, 6, 13, 27]

private theorem bfs1301 : bfsCheck 14 (adjData adj1301) (witnessData witness1301) = true := Eq.refl true

private theorem scores1301 : scoresCheck 14 2 (witnessData witness1301) scaled1301.toList = true := Eq.refl true

private theorem margin1301 : marginCheck 14 (adjData adj1301) scaled1301.toList = true := Eq.refl true

private def vertices1301 : Vector code1301.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1301.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1301.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1301.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1301.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1301.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1301.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1301.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1301.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1301.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1301.extra 4))⟩]

private def edges1301 : List (code1301.Vertex × code1301.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1301.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1301.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1301.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1301.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1301.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1301.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1301.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1301.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1301.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1301.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1301.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1301.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1301.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1301.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1301.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1301.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1301.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1301.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1301.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1301.extra 4))⟩, Sum.inl 3)]

private theorem increasing1301 : MostafaCompact.increasing (vertices1301.toList.map (vertexKey code1301)) = true := Eq.refl true

private theorem verticesChecked1301 : (letI := codeOrder code1301; vertexVector code1301.Vertex) = vertices1301 :=
  vertexVector_of_increasing code1301 vertices1301 increasing1301

private theorem edgesChecked1301 : ((orderedEdges code1301) == edges1301) = true := Eq.refl true

private theorem adjRaw1301 : ((predecessorsFrom code1301 vertices1301 edges1301).toList == adj1301.toList) = true := Eq.refl true

private theorem adjChecked1301 : (letI := codeOrder code1301; indexedPredecessors code1301.graph) = adj1301 := by
  rw [← predecessorsFrom_eq, verticesChecked1301, beq_iff_eq.mp edgesChecked1301]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1301)

private theorem serial1301 : serialCode code1301 = [17, 290, 306, 560, 565] := Eq.refl [17, 290, 306, 560, 565]

private theorem decoded1301 : decodeKey 4 [17, 290, 306, 560, 565] = some code1301 := by
  rw [← serial1301]
  exact decodeKey_serial code1301 (by decide) (by decide +kernel)

private def code1302 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 1, 4].get⟩

private def adj1302 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 10], [2, 6], [8, 9, 13], [3, 4], [2, 8], [5, 7], [3, 5], [3, 11], [10, 12], [11, 13], [5, 12]]

private def witness1302 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1302 : Vector Nat 14 := #v[0, 24, 55, 48, 32, 48, 35, 32, 35, 19, 20, 10, 10, 20]

private theorem bfs1302 : bfsCheck 14 (adjData adj1302) (witnessData witness1302) = true := Eq.refl true

private theorem scores1302 : scoresCheck 14 2 (witnessData witness1302) scaled1302.toList = true := Eq.refl true

private theorem margin1302 : marginCheck 14 (adjData adj1302) scaled1302.toList = true := Eq.refl true

private def vertices1302 : Vector code1302.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1302.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1302.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1302.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1302.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1302.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1302.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1302.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1302.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1302.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1302.extra 4))⟩]

private def edges1302 : List (code1302.Vertex × code1302.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1302.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1302.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1302.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1302.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1302.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1302.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1302.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1302.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1302.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1302.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1302.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1302.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1302.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1302.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1302.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1302.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1302.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1302.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1302.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1302.extra 4))⟩, Sum.inl 3)]

private theorem increasing1302 : MostafaCompact.increasing (vertices1302.toList.map (vertexKey code1302)) = true := Eq.refl true

private theorem verticesChecked1302 : (letI := codeOrder code1302; vertexVector code1302.Vertex) = vertices1302 :=
  vertexVector_of_increasing code1302 vertices1302 increasing1302

private theorem edgesChecked1302 : ((orderedEdges code1302) == edges1302) = true := Eq.refl true

private theorem adjRaw1302 : ((predecessorsFrom code1302 vertices1302 edges1302).toList == adj1302.toList) = true := Eq.refl true

private theorem adjChecked1302 : (letI := codeOrder code1302; indexedPredecessors code1302.graph) = adj1302 := by
  rw [← predecessorsFrom_eq, verticesChecked1302, beq_iff_eq.mp edgesChecked1302]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1302)

private theorem serial1302 : serialCode code1302 = [17, 290, 306, 561, 564] := Eq.refl [17, 290, 306, 561, 564]

private theorem decoded1302 : decodeKey 4 [17, 290, 306, 561, 564] = some code1302 := by
  rw [← serial1302]
  exact decodeKey_serial code1302 (by decide) (by decide +kernel)

private def code1303 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 2, 3].get⟩

private def adj1303 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 11], [2, 6], [8, 10, 13], [3, 4], [2, 8], [5, 7], [3, 10], [5, 9], [3, 12], [11, 13], [5, 12]]

private def witness1303 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1303 : Vector Nat 14 := #v[0, 24, 58, 43, 34, 43, 35, 34, 35, 14, 14, 16, 12, 16]

private theorem bfs1303 : bfsCheck 14 (adjData adj1303) (witnessData witness1303) = true := Eq.refl true

private theorem scores1303 : scoresCheck 14 2 (witnessData witness1303) scaled1303.toList = true := Eq.refl true

private theorem margin1303 : marginCheck 14 (adjData adj1303) scaled1303.toList = true := Eq.refl true

private def vertices1303 : Vector code1303.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1303.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1303.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1303.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1303.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1303.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1303.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1303.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1303.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1303.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1303.extra 4))⟩]

private def edges1303 : List (code1303.Vertex × code1303.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1303.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1303.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1303.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1303.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1303.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1303.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1303.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1303.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1303.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1303.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1303.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1303.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1303.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1303.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1303.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1303.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1303.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1303.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1303.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1303.extra 4))⟩, Sum.inl 3)]

private theorem increasing1303 : MostafaCompact.increasing (vertices1303.toList.map (vertexKey code1303)) = true := Eq.refl true

private theorem verticesChecked1303 : (letI := codeOrder code1303; vertexVector code1303.Vertex) = vertices1303 :=
  vertexVector_of_increasing code1303 vertices1303 increasing1303

private theorem edgesChecked1303 : ((orderedEdges code1303) == edges1303) = true := Eq.refl true

private theorem adjRaw1303 : ((predecessorsFrom code1303 vertices1303 edges1303).toList == adj1303.toList) = true := Eq.refl true

private theorem adjChecked1303 : (letI := codeOrder code1303; indexedPredecessors code1303.graph) = adj1303 := by
  rw [← predecessorsFrom_eq, verticesChecked1303, beq_iff_eq.mp edgesChecked1303]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1303)

private theorem serial1303 : serialCode code1303 = [17, 290, 306, 562, 563] := Eq.refl [17, 290, 306, 562, 563]

private theorem decoded1303 : decodeKey 4 [17, 290, 306, 562, 563] = some code1303 := by
  rw [← serial1303]
  exact decodeKey_serial code1303 (by decide) (by decide +kernel)

private def code1304 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 0, 4].get⟩

private def adj1304 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 10], [2, 6], [3, 9, 13], [3, 4], [2, 8], [7, 9], [5, 8], [3, 11], [10, 12], [11, 13], [5, 12]]

private def witness1304 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (6, 3), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 3), (7, 3), (6, 3), (3, 2), (5, 2), (2, 1), (4, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1304 : Vector Nat 14 := #v[0, 72, 164, 178, 119, 154, 131, 72, 79, 91, 64, 24, 20, 56]

private theorem bfs1304 : bfsCheck 14 (adjData adj1304) (witnessData witness1304) = true := Eq.refl true

private theorem scores1304 : scoresCheck 14 6 (witnessData witness1304) scaled1304.toList = true := Eq.refl true

private theorem margin1304 : marginCheck 14 (adjData adj1304) scaled1304.toList = true := Eq.refl true

private def vertices1304 : Vector code1304.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1304.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1304.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1304.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1304.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1304.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1304.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1304.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1304.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1304.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1304.extra 4))⟩]

private def edges1304 : List (code1304.Vertex × code1304.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1304.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1304.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1304.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1304.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1304.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1304.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1304.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1304.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1304.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1304.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1304.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1304.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1304.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1304.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1304.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1304.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1304.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1304.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1304.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1304.extra 4))⟩, Sum.inl 3)]

private theorem increasing1304 : MostafaCompact.increasing (vertices1304.toList.map (vertexKey code1304)) = true := Eq.refl true

private theorem verticesChecked1304 : (letI := codeOrder code1304; vertexVector code1304.Vertex) = vertices1304 :=
  vertexVector_of_increasing code1304 vertices1304 increasing1304

private theorem edgesChecked1304 : ((orderedEdges code1304) == edges1304) = true := Eq.refl true

private theorem adjRaw1304 : ((predecessorsFrom code1304 vertices1304 edges1304).toList == adj1304.toList) = true := Eq.refl true

private theorem adjChecked1304 : (letI := codeOrder code1304; indexedPredecessors code1304.graph) = adj1304 := by
  rw [← predecessorsFrom_eq, verticesChecked1304, beq_iff_eq.mp edgesChecked1304]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1304)

private theorem serial1304 : serialCode code1304 = [17, 290, 307, 560, 564] := Eq.refl [17, 290, 307, 560, 564]

private theorem decoded1304 : decodeKey 4 [17, 290, 307, 560, 564] = some code1304 := by
  rw [← serial1304]
  exact decodeKey_serial code1304 (by decide) (by decide +kernel)

private def code1305 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 1, 3].get⟩

private def adj1305 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [6, 10, 11], [2, 6], [9, 10, 13], [3, 4], [2, 8], [7, 9], [5, 8], [3, 5], [3, 12], [11, 13], [5, 12]]

private def witness1305 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 1), (5, 2), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 2), (5, 2), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1305 : Vector Nat 14 := #v[0, 24, 58, 48, 38, 40, 40, 30, 30, 32, 18, 16, 8, 12]

private theorem bfs1305 : bfsCheck 14 (adjData adj1305) (witnessData witness1305) = true := Eq.refl true

private theorem scores1305 : scoresCheck 14 2 (witnessData witness1305) scaled1305.toList = true := Eq.refl true

private theorem margin1305 : marginCheck 14 (adjData adj1305) scaled1305.toList = true := Eq.refl true

private def vertices1305 : Vector code1305.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1305.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1305.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1305.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1305.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1305.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1305.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1305.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1305.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1305.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1305.extra 4))⟩]

private def edges1305 : List (code1305.Vertex × code1305.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1305.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1305.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1305.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1305.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1305.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1305.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1305.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1305.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1305.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1305.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1305.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1305.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1305.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1305.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1305.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1305.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1305.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1305.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1305.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1305.extra 4))⟩, Sum.inl 3)]

private theorem increasing1305 : MostafaCompact.increasing (vertices1305.toList.map (vertexKey code1305)) = true := Eq.refl true

private theorem verticesChecked1305 : (letI := codeOrder code1305; vertexVector code1305.Vertex) = vertices1305 :=
  vertexVector_of_increasing code1305 vertices1305 increasing1305

private theorem edgesChecked1305 : ((orderedEdges code1305) == edges1305) = true := Eq.refl true

private theorem adjRaw1305 : ((predecessorsFrom code1305 vertices1305 edges1305).toList == adj1305.toList) = true := Eq.refl true

private theorem adjChecked1305 : (letI := codeOrder code1305; indexedPredecessors code1305.graph) = adj1305 := by
  rw [← predecessorsFrom_eq, verticesChecked1305, beq_iff_eq.mp edgesChecked1305]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1305)

private theorem serial1305 : serialCode code1305 = [17, 290, 307, 561, 563] := Eq.refl [17, 290, 307, 561, 563]

private theorem decoded1305 : decodeKey 4 [17, 290, 307, 561, 563] = some code1305 := by
  rw [← serial1305]
  exact decodeKey_serial code1305 (by decide) (by decide +kernel)

private def code1306 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 2, 2].get⟩

private def adj1306 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [6, 10, 12], [2, 6], [9, 11, 13], [3, 4], [2, 8], [7, 9], [5, 8], [3, 11], [5, 10], [3, 13], [5, 12]]

private def witness1306 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 1), (5, 3), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (5, 3), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (5, 3), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (0, 1), (3, 1), (4, 1), (5, 3), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 3), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (4, 1), (1, 1), (5, 3), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1306 : Vector Nat 14 := #v[0, 72, 180, 134, 118, 110, 120, 96, 94, 96, 45, 39, 45, 39]

private theorem bfs1306 : bfsCheck 14 (adjData adj1306) (witnessData witness1306) = true := Eq.refl true

private theorem scores1306 : scoresCheck 14 6 (witnessData witness1306) scaled1306.toList = true := Eq.refl true

private theorem margin1306 : marginCheck 14 (adjData adj1306) scaled1306.toList = true := Eq.refl true

private def vertices1306 : Vector code1306.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1306.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1306.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1306.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1306.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1306.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1306.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1306.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1306.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1306.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1306.extra 4))⟩]

private def edges1306 : List (code1306.Vertex × code1306.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1306.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1306.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1306.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1306.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1306.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1306.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1306.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1306.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1306.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1306.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1306.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1306.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1306.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1306.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1306.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1306.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1306.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1306.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1306.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1306.extra 4))⟩, Sum.inl 3)]

private theorem increasing1306 : MostafaCompact.increasing (vertices1306.toList.map (vertexKey code1306)) = true := Eq.refl true

private theorem verticesChecked1306 : (letI := codeOrder code1306; vertexVector code1306.Vertex) = vertices1306 :=
  vertexVector_of_increasing code1306 vertices1306 increasing1306

private theorem edgesChecked1306 : ((orderedEdges code1306) == edges1306) = true := Eq.refl true

private theorem adjRaw1306 : ((predecessorsFrom code1306 vertices1306 edges1306).toList == adj1306.toList) = true := Eq.refl true

private theorem adjChecked1306 : (letI := codeOrder code1306; indexedPredecessors code1306.graph) = adj1306 := by
  rw [← predecessorsFrom_eq, verticesChecked1306, beq_iff_eq.mp edgesChecked1306]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1306)

private theorem serial1306 : serialCode code1306 = [17, 290, 307, 562, 562] := Eq.refl [17, 290, 307, 562, 562]

private theorem decoded1306 : decodeKey 4 [17, 290, 307, 562, 562] = some code1306 := by
  rw [← serial1306]
  exact decodeKey_serial code1306 (by decide) (by decide +kernel)

private def code1307 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 4, 0, 3].get⟩

private def adj1307 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 11], [2, 6], [3, 10, 13], [3, 4], [2, 8], [7, 9], [8, 10], [5, 9], [3, 12], [11, 13], [5, 12]]

private def witness1307 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1307 : Vector Nat 14 := #v[0, 24, 59, 57, 45, 45, 47, 24, 23, 25, 27, 13, 2, 9]

private theorem bfs1307 : bfsCheck 14 (adjData adj1307) (witnessData witness1307) = true := Eq.refl true

private theorem scores1307 : scoresCheck 14 2 (witnessData witness1307) scaled1307.toList = true := Eq.refl true

private theorem margin1307 : marginCheck 14 (adjData adj1307) scaled1307.toList = true := Eq.refl true

private def vertices1307 : Vector code1307.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1307.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1307.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1307.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1307.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1307.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1307.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1307.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1307.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1307.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1307.extra 4))⟩]

private def edges1307 : List (code1307.Vertex × code1307.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1307.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1307.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1307.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1307.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1307.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1307.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1307.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1307.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1307.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1307.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1307.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1307.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1307.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1307.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1307.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1307.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1307.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1307.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1307.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1307.extra 4))⟩, Sum.inl 3)]

private theorem increasing1307 : MostafaCompact.increasing (vertices1307.toList.map (vertexKey code1307)) = true := Eq.refl true

private theorem verticesChecked1307 : (letI := codeOrder code1307; vertexVector code1307.Vertex) = vertices1307 :=
  vertexVector_of_increasing code1307 vertices1307 increasing1307

private theorem edgesChecked1307 : ((orderedEdges code1307) == edges1307) = true := Eq.refl true

private theorem adjRaw1307 : ((predecessorsFrom code1307 vertices1307 edges1307).toList == adj1307.toList) = true := Eq.refl true

private theorem adjChecked1307 : (letI := codeOrder code1307; indexedPredecessors code1307.graph) = adj1307 := by
  rw [← predecessorsFrom_eq, verticesChecked1307, beq_iff_eq.mp edgesChecked1307]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1307)

private theorem serial1307 : serialCode code1307 = [17, 290, 308, 560, 563] := Eq.refl [17, 290, 308, 560, 563]

private theorem decoded1307 : decodeKey 4 [17, 290, 308, 560, 563] = some code1307 := by
  rw [← serial1307]
  exact decodeKey_serial code1307 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1296).take 12 = [[17, 289, 308, 562, 562], [17, 289, 309, 560, 563], [17, 289, 309, 561, 562], [17, 289, 310, 560, 562], [17, 289, 310, 561, 561], [17, 290, 306, 560, 565], [17, 290, 306, 561, 564], [17, 290, 306, 562, 563], [17, 290, 307, 560, 564], [17, 290, 307, 561, 563], [17, 290, 307, 562, 562], [17, 290, 308, 560, 563]] :=
  Eq.refl [[17, 289, 308, 562, 562], [17, 289, 309, 560, 563], [17, 289, 309, 561, 562], [17, 289, 310, 560, 562], [17, 289, 310, 561, 561], [17, 290, 306, 560, 565], [17, 290, 306, 561, 564], [17, 290, 306, 562, 563], [17, 290, 307, 560, 564], [17, 290, 307, 561, 563], [17, 290, 307, 562, 562], [17, 290, 308, 560, 563]]

theorem slice1296 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1296 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1296 (MostafaFinal.strict_of_compact code1296 adj1296 witness1296
    scaled1296 6 adjChecked1296.symm bfs1296 scores1296 margin1296)
  (scoresOn_cons decoded1297 (MostafaFinal.strict_of_compact code1297 adj1297 witness1297
    scaled1297 2 adjChecked1297.symm bfs1297 scores1297 margin1297)
  (scoresOn_cons decoded1298 (MostafaFinal.strict_of_compact code1298 adj1298 witness1298
    scaled1298 2 adjChecked1298.symm bfs1298 scores1298 margin1298)
  (scoresOn_cons decoded1299 (MostafaFinal.strict_of_compact code1299 adj1299 witness1299
    scaled1299 6 adjChecked1299.symm bfs1299 scores1299 margin1299)
  (scoresOn_cons decoded1300 (MostafaFinal.strict_of_compact code1300 adj1300 witness1300
    scaled1300 2 adjChecked1300.symm bfs1300 scores1300 margin1300)
  (scoresOn_cons decoded1301 (MostafaFinal.strict_of_compact code1301 adj1301 witness1301
    scaled1301 2 adjChecked1301.symm bfs1301 scores1301 margin1301)
  (scoresOn_cons decoded1302 (MostafaFinal.strict_of_compact code1302 adj1302 witness1302
    scaled1302 2 adjChecked1302.symm bfs1302 scores1302 margin1302)
  (scoresOn_cons decoded1303 (MostafaFinal.strict_of_compact code1303 adj1303 witness1303
    scaled1303 2 adjChecked1303.symm bfs1303 scores1303 margin1303)
  (scoresOn_cons decoded1304 (MostafaFinal.strict_of_compact code1304 adj1304 witness1304
    scaled1304 6 adjChecked1304.symm bfs1304 scores1304 margin1304)
  (scoresOn_cons decoded1305 (MostafaFinal.strict_of_compact code1305 adj1305 witness1305
    scaled1305 2 adjChecked1305.symm bfs1305 scores1305 margin1305)
  (scoresOn_cons decoded1306 (MostafaFinal.strict_of_compact code1306 adj1306 witness1306
    scaled1306 6 adjChecked1306.symm bfs1306 scores1306 margin1306)
  (scoresOn_cons decoded1307 (MostafaFinal.strict_of_compact code1307 adj1307 witness1307
    scaled1307 2 adjChecked1307.symm bfs1307 scores1307 margin1307)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1296N12
