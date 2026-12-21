/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1380N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1380 through 1391. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1380N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1380 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 1, 4].get⟩

private def adj1380 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 10], [2, 4], [8, 9, 13], [2, 3], [2, 6], [4, 6], [4, 11], [10, 12], [11, 13], [6, 12]]

private def witness1380 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (0, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1380 : Vector Nat 14 := #v[0, 24, 78, 44, 43, 37, 43, 60, 37, 10, 20, 8, 8, 20]

private theorem bfs1380 : bfsCheck 14 (adjData adj1380) (witnessData witness1380) = true := Eq.refl true

private theorem scores1380 : scoresCheck 14 2 (witnessData witness1380) scaled1380.toList = true := Eq.refl true

private theorem margin1380 : marginCheck 14 (adjData adj1380) scaled1380.toList = true := Eq.refl true

private def vertices1380 : Vector code1380.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1380.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1380.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1380.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1380.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1380.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1380.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1380.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1380.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1380.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1380.extra 4))⟩]

private def edges1380 : List (code1380.Vertex × code1380.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1380.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1380.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1380.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1380.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1380.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1380.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1380.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1380.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1380.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1380.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1380.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1380.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1380.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1380.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1380.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1380.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1380.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1380.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1380.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1380.extra 4))⟩, Sum.inl 3)]

private theorem increasing1380 : MostafaCompact.increasing (vertices1380.toList.map (vertexKey code1380)) = true := Eq.refl true

private theorem verticesChecked1380 : (letI := codeOrder code1380; vertexVector code1380.Vertex) = vertices1380 :=
  vertexVector_of_increasing code1380 vertices1380 increasing1380

private theorem edgesChecked1380 : ((orderedEdges code1380) == edges1380) = true := Eq.refl true

private theorem adjRaw1380 : ((predecessorsFrom code1380 vertices1380 edges1380).toList == adj1380.toList) = true := Eq.refl true

private theorem adjChecked1380 : (letI := codeOrder code1380; indexedPredecessors code1380.graph) = adj1380 := by
  rw [← predecessorsFrom_eq, verticesChecked1380, beq_iff_eq.mp edgesChecked1380]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1380)

private theorem serial1380 : serialCode code1380 = [19, 289, 305, 561, 564] := Eq.refl [19, 289, 305, 561, 564]

private theorem decoded1380 : decodeKey 4 [19, 289, 305, 561, 564] = some code1380 := by
  rw [← serial1380]
  exact decodeKey_serial code1380 (by decide) (by decide +kernel)

private def code1381 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 2, 3].get⟩

private def adj1381 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 11], [2, 4], [8, 10, 13], [2, 3], [2, 6], [4, 10], [6, 9], [4, 12], [11, 13], [6, 12]]

private def witness1381 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (7, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1381 : Vector Nat 14 := #v[0, 24, 80, 44, 41, 38, 41, 60, 38, 8, 8, 14, 8, 14]

private theorem bfs1381 : bfsCheck 14 (adjData adj1381) (witnessData witness1381) = true := Eq.refl true

private theorem scores1381 : scoresCheck 14 2 (witnessData witness1381) scaled1381.toList = true := Eq.refl true

private theorem margin1381 : marginCheck 14 (adjData adj1381) scaled1381.toList = true := Eq.refl true

private def vertices1381 : Vector code1381.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1381.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1381.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1381.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1381.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1381.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1381.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1381.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1381.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1381.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1381.extra 4))⟩]

private def edges1381 : List (code1381.Vertex × code1381.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1381.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1381.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1381.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1381.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1381.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1381.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1381.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1381.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1381.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1381.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1381.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1381.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1381.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1381.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1381.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1381.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1381.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1381.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1381.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1381.extra 4))⟩, Sum.inl 3)]

private theorem increasing1381 : MostafaCompact.increasing (vertices1381.toList.map (vertexKey code1381)) = true := Eq.refl true

private theorem verticesChecked1381 : (letI := codeOrder code1381; vertexVector code1381.Vertex) = vertices1381 :=
  vertexVector_of_increasing code1381 vertices1381 increasing1381

private theorem edgesChecked1381 : ((orderedEdges code1381) == edges1381) = true := Eq.refl true

private theorem adjRaw1381 : ((predecessorsFrom code1381 vertices1381 edges1381).toList == adj1381.toList) = true := Eq.refl true

private theorem adjChecked1381 : (letI := codeOrder code1381; indexedPredecessors code1381.graph) = adj1381 := by
  rw [← predecessorsFrom_eq, verticesChecked1381, beq_iff_eq.mp edgesChecked1381]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1381)

private theorem serial1381 : serialCode code1381 = [19, 289, 305, 562, 563] := Eq.refl [19, 289, 305, 562, 563]

private theorem decoded1381 : decodeKey 4 [19, 289, 305, 562, 563] = some code1381 := by
  rw [← serial1381]
  exact decodeKey_serial code1381 (by decide) (by decide +kernel)

private def code1382 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 2, 0, 4].get⟩

private def adj1382 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 10], [2, 4], [4, 9, 13], [2, 3], [2, 9], [6, 8], [4, 11], [10, 12], [11, 13], [6, 12]]

private def witness1382 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 3), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (3, 2), (5, 1), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 3), (8, 3), (5, 3), (7, 3), (3, 2), (4, 2), (2, 1), (6, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1382 : Vector Nat 14 := #v[0, 72, 233, 132, 174, 148, 126, 180, 73, 68, 68, 25, 17, 52]

private theorem bfs1382 : bfsCheck 14 (adjData adj1382) (witnessData witness1382) = true := Eq.refl true

private theorem scores1382 : scoresCheck 14 6 (witnessData witness1382) scaled1382.toList = true := Eq.refl true

private theorem margin1382 : marginCheck 14 (adjData adj1382) scaled1382.toList = true := Eq.refl true

private def vertices1382 : Vector code1382.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1382.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1382.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1382.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1382.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1382.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1382.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1382.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1382.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1382.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1382.extra 4))⟩]

private def edges1382 : List (code1382.Vertex × code1382.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1382.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1382.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1382.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1382.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1382.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1382.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1382.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1382.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1382.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1382.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1382.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1382.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1382.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1382.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1382.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1382.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1382.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1382.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1382.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1382.extra 4))⟩, Sum.inl 3)]

private theorem increasing1382 : MostafaCompact.increasing (vertices1382.toList.map (vertexKey code1382)) = true := Eq.refl true

private theorem verticesChecked1382 : (letI := codeOrder code1382; vertexVector code1382.Vertex) = vertices1382 :=
  vertexVector_of_increasing code1382 vertices1382 increasing1382

private theorem edgesChecked1382 : ((orderedEdges code1382) == edges1382) = true := Eq.refl true

private theorem adjRaw1382 : ((predecessorsFrom code1382 vertices1382 edges1382).toList == adj1382.toList) = true := Eq.refl true

private theorem adjChecked1382 : (letI := codeOrder code1382; indexedPredecessors code1382.graph) = adj1382 := by
  rw [← predecessorsFrom_eq, verticesChecked1382, beq_iff_eq.mp edgesChecked1382]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1382)

private theorem serial1382 : serialCode code1382 = [19, 289, 306, 560, 564] := Eq.refl [19, 289, 306, 560, 564]

private theorem decoded1382 : decodeKey 4 [19, 289, 306, 560, 564] = some code1382 := by
  rw [← serial1382]
  exact decodeKey_serial code1382 (by decide) (by decide +kernel)

private def code1383 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 2, 1, 3].get⟩

private def adj1383 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 10, 11], [2, 4], [9, 10, 13], [2, 3], [2, 9], [6, 8], [4, 6], [4, 12], [11, 13], [6, 12]]

private def witness1383 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (3, 2), (4, 1), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 2), (4, 2), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1383 : Vector Nat 14 := #v[0, 24, 80, 44, 47, 44, 31, 60, 32, 28, 10, 17, 6, 9]

private theorem bfs1383 : bfsCheck 14 (adjData adj1383) (witnessData witness1383) = true := Eq.refl true

private theorem scores1383 : scoresCheck 14 2 (witnessData witness1383) scaled1383.toList = true := Eq.refl true

private theorem margin1383 : marginCheck 14 (adjData adj1383) scaled1383.toList = true := Eq.refl true

private def vertices1383 : Vector code1383.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1383.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1383.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1383.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1383.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1383.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1383.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1383.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1383.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1383.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1383.extra 4))⟩]

private def edges1383 : List (code1383.Vertex × code1383.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1383.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1383.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1383.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1383.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1383.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1383.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1383.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1383.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1383.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1383.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1383.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1383.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1383.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1383.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1383.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1383.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1383.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1383.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1383.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1383.extra 4))⟩, Sum.inl 3)]

private theorem increasing1383 : MostafaCompact.increasing (vertices1383.toList.map (vertexKey code1383)) = true := Eq.refl true

private theorem verticesChecked1383 : (letI := codeOrder code1383; vertexVector code1383.Vertex) = vertices1383 :=
  vertexVector_of_increasing code1383 vertices1383 increasing1383

private theorem edgesChecked1383 : ((orderedEdges code1383) == edges1383) = true := Eq.refl true

private theorem adjRaw1383 : ((predecessorsFrom code1383 vertices1383 edges1383).toList == adj1383.toList) = true := Eq.refl true

private theorem adjChecked1383 : (letI := codeOrder code1383; indexedPredecessors code1383.graph) = adj1383 := by
  rw [← predecessorsFrom_eq, verticesChecked1383, beq_iff_eq.mp edgesChecked1383]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1383)

private theorem serial1383 : serialCode code1383 = [19, 289, 306, 561, 563] := Eq.refl [19, 289, 306, 561, 563]

private theorem decoded1383 : decodeKey 4 [19, 289, 306, 561, 563] = some code1383 := by
  rw [← serial1383]
  exact decodeKey_serial code1383 (by decide) (by decide +kernel)

private def code1384 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 2, 2, 2].get⟩

private def adj1384 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 10, 12], [2, 4], [9, 11, 13], [2, 3], [2, 9], [6, 8], [4, 11], [6, 10], [4, 13], [6, 12]]

private def witness1384 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (4, 3), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (4, 3), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 3), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1384 : Vector Nat 14 := #v[0, 72, 244, 132, 136, 134, 88, 180, 100, 86, 37, 25, 37, 25]

private theorem bfs1384 : bfsCheck 14 (adjData adj1384) (witnessData witness1384) = true := Eq.refl true

private theorem scores1384 : scoresCheck 14 6 (witnessData witness1384) scaled1384.toList = true := Eq.refl true

private theorem margin1384 : marginCheck 14 (adjData adj1384) scaled1384.toList = true := Eq.refl true

private def vertices1384 : Vector code1384.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1384.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1384.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1384.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1384.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1384.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1384.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1384.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1384.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1384.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1384.extra 4))⟩]

private def edges1384 : List (code1384.Vertex × code1384.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1384.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1384.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1384.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1384.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1384.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1384.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1384.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1384.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1384.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1384.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1384.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1384.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1384.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1384.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1384.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1384.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1384.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1384.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1384.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1384.extra 4))⟩, Sum.inl 3)]

private theorem increasing1384 : MostafaCompact.increasing (vertices1384.toList.map (vertexKey code1384)) = true := Eq.refl true

private theorem verticesChecked1384 : (letI := codeOrder code1384; vertexVector code1384.Vertex) = vertices1384 :=
  vertexVector_of_increasing code1384 vertices1384 increasing1384

private theorem edgesChecked1384 : ((orderedEdges code1384) == edges1384) = true := Eq.refl true

private theorem adjRaw1384 : ((predecessorsFrom code1384 vertices1384 edges1384).toList == adj1384.toList) = true := Eq.refl true

private theorem adjChecked1384 : (letI := codeOrder code1384; indexedPredecessors code1384.graph) = adj1384 := by
  rw [← predecessorsFrom_eq, verticesChecked1384, beq_iff_eq.mp edgesChecked1384]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1384)

private theorem serial1384 : serialCode code1384 = [19, 289, 306, 562, 562] := Eq.refl [19, 289, 306, 562, 562]

private theorem decoded1384 : decodeKey 4 [19, 289, 306, 562, 562] = some code1384 := by
  rw [← serial1384]
  exact decodeKey_serial code1384 (by decide) (by decide +kernel)

private def code1385 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 3, 0, 3].get⟩

private def adj1385 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 11], [2, 4], [4, 10, 13], [2, 3], [2, 9], [8, 10], [6, 9], [4, 12], [11, 13], [6, 12]]

private def witness1385 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1385 : Vector Nat 14 := #v[0, 24, 81, 44, 59, 55, 35, 60, 22, 17, 15, 15, 2, 7]

private theorem bfs1385 : bfsCheck 14 (adjData adj1385) (witnessData witness1385) = true := Eq.refl true

private theorem scores1385 : scoresCheck 14 2 (witnessData witness1385) scaled1385.toList = true := Eq.refl true

private theorem margin1385 : marginCheck 14 (adjData adj1385) scaled1385.toList = true := Eq.refl true

private def vertices1385 : Vector code1385.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1385.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1385.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1385.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1385.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1385.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1385.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1385.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1385.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1385.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1385.extra 4))⟩]

private def edges1385 : List (code1385.Vertex × code1385.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1385.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1385.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1385.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1385.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1385.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1385.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1385.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1385.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1385.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1385.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1385.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1385.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1385.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1385.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1385.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1385.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1385.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1385.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1385.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1385.extra 4))⟩, Sum.inl 3)]

private theorem increasing1385 : MostafaCompact.increasing (vertices1385.toList.map (vertexKey code1385)) = true := Eq.refl true

private theorem verticesChecked1385 : (letI := codeOrder code1385; vertexVector code1385.Vertex) = vertices1385 :=
  vertexVector_of_increasing code1385 vertices1385 increasing1385

private theorem edgesChecked1385 : ((orderedEdges code1385) == edges1385) = true := Eq.refl true

private theorem adjRaw1385 : ((predecessorsFrom code1385 vertices1385 edges1385).toList == adj1385.toList) = true := Eq.refl true

private theorem adjChecked1385 : (letI := codeOrder code1385; indexedPredecessors code1385.graph) = adj1385 := by
  rw [← predecessorsFrom_eq, verticesChecked1385, beq_iff_eq.mp edgesChecked1385]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1385)

private theorem serial1385 : serialCode code1385 = [19, 289, 307, 560, 563] := Eq.refl [19, 289, 307, 560, 563]

private theorem decoded1385 : decodeKey 4 [19, 289, 307, 560, 563] = some code1385 := by
  rw [← serial1385]
  exact decodeKey_serial code1385 (by decide) (by decide +kernel)

private def code1386 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 3, 1, 2].get⟩

private def adj1386 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 11, 12], [2, 4], [10, 11, 13], [2, 3], [2, 9], [8, 10], [6, 9], [4, 6], [4, 13], [6, 12]]

private def witness1386 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (8, 2), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (7, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (6, 2), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (0, 1), (5, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1386 : Vector Nat 14 := #v[0, 24, 83, 44, 49, 51, 21, 60, 29, 23, 19, 13, 14, 6]

private theorem bfs1386 : bfsCheck 14 (adjData adj1386) (witnessData witness1386) = true := Eq.refl true

private theorem scores1386 : scoresCheck 14 2 (witnessData witness1386) scaled1386.toList = true := Eq.refl true

private theorem margin1386 : marginCheck 14 (adjData adj1386) scaled1386.toList = true := Eq.refl true

private def vertices1386 : Vector code1386.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1386.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1386.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1386.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1386.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1386.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1386.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1386.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1386.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1386.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1386.extra 4))⟩]

private def edges1386 : List (code1386.Vertex × code1386.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1386.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1386.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1386.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1386.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1386.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1386.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1386.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1386.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1386.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1386.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1386.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1386.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1386.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1386.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1386.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1386.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1386.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1386.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1386.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1386.extra 4))⟩, Sum.inl 3)]

private theorem increasing1386 : MostafaCompact.increasing (vertices1386.toList.map (vertexKey code1386)) = true := Eq.refl true

private theorem verticesChecked1386 : (letI := codeOrder code1386; vertexVector code1386.Vertex) = vertices1386 :=
  vertexVector_of_increasing code1386 vertices1386 increasing1386

private theorem edgesChecked1386 : ((orderedEdges code1386) == edges1386) = true := Eq.refl true

private theorem adjRaw1386 : ((predecessorsFrom code1386 vertices1386 edges1386).toList == adj1386.toList) = true := Eq.refl true

private theorem adjChecked1386 : (letI := codeOrder code1386; indexedPredecessors code1386.graph) = adj1386 := by
  rw [← predecessorsFrom_eq, verticesChecked1386, beq_iff_eq.mp edgesChecked1386]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1386)

private theorem serial1386 : serialCode code1386 = [19, 289, 307, 561, 562] := Eq.refl [19, 289, 307, 561, 562]

private theorem decoded1386 : decodeKey 4 [19, 289, 307, 561, 562] = some code1386 := by
  rw [← serial1386]
  exact decodeKey_serial code1386 (by decide) (by decide +kernel)

private def code1387 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 4, 0, 2].get⟩

private def adj1387 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 12], [2, 4], [4, 11, 13], [2, 3], [2, 9], [8, 10], [9, 11], [6, 10], [4, 13], [6, 12]]

private def witness1387 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 1), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 2), (4, 1), (4, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (3, 2), (1, 1), (5, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1387 : Vector Nat 14 := #v[0, 72, 255, 132, 158, 159, 98, 180, 89, 65, 51, 51, 23, 11]

private theorem bfs1387 : bfsCheck 14 (adjData adj1387) (witnessData witness1387) = true := Eq.refl true

private theorem scores1387 : scoresCheck 14 6 (witnessData witness1387) scaled1387.toList = true := Eq.refl true

private theorem margin1387 : marginCheck 14 (adjData adj1387) scaled1387.toList = true := Eq.refl true

private def vertices1387 : Vector code1387.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1387.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1387.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1387.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1387.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1387.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1387.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1387.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1387.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1387.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1387.extra 4))⟩]

private def edges1387 : List (code1387.Vertex × code1387.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1387.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1387.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1387.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1387.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1387.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1387.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1387.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1387.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1387.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1387.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1387.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1387.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1387.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1387.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1387.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1387.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1387.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1387.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1387.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1387.extra 4))⟩, Sum.inl 3)]

private theorem increasing1387 : MostafaCompact.increasing (vertices1387.toList.map (vertexKey code1387)) = true := Eq.refl true

private theorem verticesChecked1387 : (letI := codeOrder code1387; vertexVector code1387.Vertex) = vertices1387 :=
  vertexVector_of_increasing code1387 vertices1387 increasing1387

private theorem edgesChecked1387 : ((orderedEdges code1387) == edges1387) = true := Eq.refl true

private theorem adjRaw1387 : ((predecessorsFrom code1387 vertices1387 edges1387).toList == adj1387.toList) = true := Eq.refl true

private theorem adjChecked1387 : (letI := codeOrder code1387; indexedPredecessors code1387.graph) = adj1387 := by
  rw [← predecessorsFrom_eq, verticesChecked1387, beq_iff_eq.mp edgesChecked1387]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1387)

private theorem serial1387 : serialCode code1387 = [19, 289, 308, 560, 562] := Eq.refl [19, 289, 308, 560, 562]

private theorem decoded1387 : decodeKey 4 [19, 289, 308, 560, 562] = some code1387 := by
  rw [← serial1387]
  exact decodeKey_serial code1387 (by decide) (by decide +kernel)

private def code1388 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 4, 1, 1].get⟩

private def adj1388 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 12, 13], [2, 4], [11, 12, 13], [2, 3], [2, 9], [8, 10], [9, 11], [6, 10], [4, 6], [4, 6]]

private def witness1388 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (8, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (7, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (6, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 1), (4, 1), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (3, 2), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 2), (4, 2), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1388 : Vector Nat 14 := #v[0, 24, 86, 44, 43, 48, 19, 60, 36, 28, 22, 16, 10, 10]

private theorem bfs1388 : bfsCheck 14 (adjData adj1388) (witnessData witness1388) = true := Eq.refl true

private theorem scores1388 : scoresCheck 14 2 (witnessData witness1388) scaled1388.toList = true := Eq.refl true

private theorem margin1388 : marginCheck 14 (adjData adj1388) scaled1388.toList = true := Eq.refl true

private def vertices1388 : Vector code1388.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1388.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1388.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1388.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1388.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1388.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1388.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1388.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1388.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1388.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1388.extra 4))⟩]

private def edges1388 : List (code1388.Vertex × code1388.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1388.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1388.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1388.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1388.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1388.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1388.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1388.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1388.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1388.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1388.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1388.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1388.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1388.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1388.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1388.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1388.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1388.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1388.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1388.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1388.extra 4))⟩, Sum.inl 3)]

private theorem increasing1388 : MostafaCompact.increasing (vertices1388.toList.map (vertexKey code1388)) = true := Eq.refl true

private theorem verticesChecked1388 : (letI := codeOrder code1388; vertexVector code1388.Vertex) = vertices1388 :=
  vertexVector_of_increasing code1388 vertices1388 increasing1388

private theorem edgesChecked1388 : ((orderedEdges code1388) == edges1388) = true := Eq.refl true

private theorem adjRaw1388 : ((predecessorsFrom code1388 vertices1388 edges1388).toList == adj1388.toList) = true := Eq.refl true

private theorem adjChecked1388 : (letI := codeOrder code1388; indexedPredecessors code1388.graph) = adj1388 := by
  rw [← predecessorsFrom_eq, verticesChecked1388, beq_iff_eq.mp edgesChecked1388]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1388)

private theorem serial1388 : serialCode code1388 = [19, 289, 308, 561, 561] := Eq.refl [19, 289, 308, 561, 561]

private theorem decoded1388 : decodeKey 4 [19, 289, 308, 561, 561] = some code1388 := by
  rw [← serial1388]
  exact decodeKey_serial code1388 (by decide) (by decide +kernel)

private def code1389 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 2, 0, 3].get⟩

private def adj1389 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [6, 7, 11], [2, 7], [4, 10, 13], [4, 5], [2, 3], [2, 10], [6, 9], [4, 12], [11, 13], [6, 12]]

private def witness1389 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (7, 1), (6, 1), (3, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (6, 1), (5, 1), (2, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (2, 1), (4, 1), (2, 1), (3, 1), (6, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1389 : Vector Nat 14 := #v[0, 24, 78, 44, 39, 37, 39, 35, 60, 37, 35, 11, 2, 11]

private theorem bfs1389 : bfsCheck 14 (adjData adj1389) (witnessData witness1389) = true := Eq.refl true

private theorem scores1389 : scoresCheck 14 2 (witnessData witness1389) scaled1389.toList = true := Eq.refl true

private theorem margin1389 : marginCheck 14 (adjData adj1389) scaled1389.toList = true := Eq.refl true

private def vertices1389 : Vector code1389.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1389.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1389.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1389.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1389.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1389.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1389.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1389.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1389.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1389.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1389.extra 4))⟩]

private def edges1389 : List (code1389.Vertex × code1389.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1389.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1389.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1389.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1389.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1389.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1389.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1389.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1389.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1389.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1389.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1389.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1389.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1389.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1389.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1389.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1389.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1389.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1389.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1389.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1389.extra 4))⟩, Sum.inl 3)]

private theorem increasing1389 : MostafaCompact.increasing (vertices1389.toList.map (vertexKey code1389)) = true := Eq.refl true

private theorem verticesChecked1389 : (letI := codeOrder code1389; vertexVector code1389.Vertex) = vertices1389 :=
  vertexVector_of_increasing code1389 vertices1389 increasing1389

private theorem edgesChecked1389 : ((orderedEdges code1389) == edges1389) = true := Eq.refl true

private theorem adjRaw1389 : ((predecessorsFrom code1389 vertices1389 edges1389).toList == adj1389.toList) = true := Eq.refl true

private theorem adjChecked1389 : (letI := codeOrder code1389; indexedPredecessors code1389.graph) = adj1389 := by
  rw [← predecessorsFrom_eq, verticesChecked1389, beq_iff_eq.mp edgesChecked1389]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1389)

private theorem serial1389 : serialCode code1389 = [19, 290, 306, 560, 563] := Eq.refl [19, 290, 306, 560, 563]

private theorem decoded1389 : decodeKey 4 [19, 290, 306, 560, 563] = some code1389 := by
  rw [← serial1389]
  exact decodeKey_serial code1389 (by decide) (by decide +kernel)

private def code1390 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 2, 1, 2].get⟩

private def adj1390 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [7, 11, 12], [2, 7], [10, 11, 13], [4, 5], [2, 3], [2, 10], [6, 9], [4, 6], [4, 13], [6, 12]]

private def witness1390 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (7, 1), (6, 1), (3, 1), (5, 1), (6, 1), (8, 2), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (6, 1), (5, 1), (2, 1), (4, 1), (5, 1), (7, 2), (7, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (6, 2), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 2), (0, 1), (3, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1390 : Vector Nat 14 := #v[0, 24, 81, 44, 33, 39, 33, 35, 60, 39, 35, 9, 6, 6]

private theorem bfs1390 : bfsCheck 14 (adjData adj1390) (witnessData witness1390) = true := Eq.refl true

private theorem scores1390 : scoresCheck 14 2 (witnessData witness1390) scaled1390.toList = true := Eq.refl true

private theorem margin1390 : marginCheck 14 (adjData adj1390) scaled1390.toList = true := Eq.refl true

private def vertices1390 : Vector code1390.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1390.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1390.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1390.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1390.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1390.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1390.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1390.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1390.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1390.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1390.extra 4))⟩]

private def edges1390 : List (code1390.Vertex × code1390.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1390.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1390.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1390.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1390.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1390.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1390.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1390.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1390.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1390.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1390.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1390.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1390.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1390.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1390.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1390.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1390.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1390.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1390.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1390.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1390.extra 4))⟩, Sum.inl 3)]

private theorem increasing1390 : MostafaCompact.increasing (vertices1390.toList.map (vertexKey code1390)) = true := Eq.refl true

private theorem verticesChecked1390 : (letI := codeOrder code1390; vertexVector code1390.Vertex) = vertices1390 :=
  vertexVector_of_increasing code1390 vertices1390 increasing1390

private theorem edgesChecked1390 : ((orderedEdges code1390) == edges1390) = true := Eq.refl true

private theorem adjRaw1390 : ((predecessorsFrom code1390 vertices1390 edges1390).toList == adj1390.toList) = true := Eq.refl true

private theorem adjChecked1390 : (letI := codeOrder code1390; indexedPredecessors code1390.graph) = adj1390 := by
  rw [← predecessorsFrom_eq, verticesChecked1390, beq_iff_eq.mp edgesChecked1390]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1390)

private theorem serial1390 : serialCode code1390 = [19, 290, 306, 561, 562] := Eq.refl [19, 290, 306, 561, 562]

private theorem decoded1390 : decodeKey 4 [19, 290, 306, 561, 562] = some code1390 := by
  rw [← serial1390]
  exact decodeKey_serial code1390 (by decide) (by decide +kernel)

private def code1391 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 3, 0, 2].get⟩

private def adj1391 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [6, 7, 12], [2, 7], [4, 11, 13], [4, 5], [2, 3], [2, 10], [9, 11], [6, 10], [4, 13], [6, 12]]

private def witness1391 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (8, 2), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 3)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (7, 2), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (6, 2), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 2), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 2), (1, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(9, 3), (8, 3), (5, 3), (7, 3), (2, 2), (4, 2), (1, 1), (3, 2), (6, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1391 : Vector Nat 14 := #v[0, 72, 245, 132, 126, 139, 90, 127, 180, 97, 83, 71, 19, 11]

private theorem bfs1391 : bfsCheck 14 (adjData adj1391) (witnessData witness1391) = true := Eq.refl true

private theorem scores1391 : scoresCheck 14 6 (witnessData witness1391) scaled1391.toList = true := Eq.refl true

private theorem margin1391 : marginCheck 14 (adjData adj1391) scaled1391.toList = true := Eq.refl true

private def vertices1391 : Vector code1391.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1391.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1391.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1391.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1391.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1391.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1391.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1391.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1391.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1391.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1391.extra 4))⟩]

private def edges1391 : List (code1391.Vertex × code1391.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1391.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1391.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1391.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1391.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1391.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1391.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1391.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1391.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1391.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1391.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1391.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1391.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1391.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1391.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1391.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1391.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1391.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1391.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1391.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1391.extra 4))⟩, Sum.inl 3)]

private theorem increasing1391 : MostafaCompact.increasing (vertices1391.toList.map (vertexKey code1391)) = true := Eq.refl true

private theorem verticesChecked1391 : (letI := codeOrder code1391; vertexVector code1391.Vertex) = vertices1391 :=
  vertexVector_of_increasing code1391 vertices1391 increasing1391

private theorem edgesChecked1391 : ((orderedEdges code1391) == edges1391) = true := Eq.refl true

private theorem adjRaw1391 : ((predecessorsFrom code1391 vertices1391 edges1391).toList == adj1391.toList) = true := Eq.refl true

private theorem adjChecked1391 : (letI := codeOrder code1391; indexedPredecessors code1391.graph) = adj1391 := by
  rw [← predecessorsFrom_eq, verticesChecked1391, beq_iff_eq.mp edgesChecked1391]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1391)

private theorem serial1391 : serialCode code1391 = [19, 290, 307, 560, 562] := Eq.refl [19, 290, 307, 560, 562]

private theorem decoded1391 : decodeKey 4 [19, 290, 307, 560, 562] = some code1391 := by
  rw [← serial1391]
  exact decodeKey_serial code1391 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1380).take 12 = [[19, 289, 305, 561, 564], [19, 289, 305, 562, 563], [19, 289, 306, 560, 564], [19, 289, 306, 561, 563], [19, 289, 306, 562, 562], [19, 289, 307, 560, 563], [19, 289, 307, 561, 562], [19, 289, 308, 560, 562], [19, 289, 308, 561, 561], [19, 290, 306, 560, 563], [19, 290, 306, 561, 562], [19, 290, 307, 560, 562]] :=
  Eq.refl [[19, 289, 305, 561, 564], [19, 289, 305, 562, 563], [19, 289, 306, 560, 564], [19, 289, 306, 561, 563], [19, 289, 306, 562, 562], [19, 289, 307, 560, 563], [19, 289, 307, 561, 562], [19, 289, 308, 560, 562], [19, 289, 308, 561, 561], [19, 290, 306, 560, 563], [19, 290, 306, 561, 562], [19, 290, 307, 560, 562]]

theorem slice1380 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1380 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1380 (MostafaFinal.strict_of_compact code1380 adj1380 witness1380
    scaled1380 2 adjChecked1380.symm bfs1380 scores1380 margin1380)
  (scoresOn_cons decoded1381 (MostafaFinal.strict_of_compact code1381 adj1381 witness1381
    scaled1381 2 adjChecked1381.symm bfs1381 scores1381 margin1381)
  (scoresOn_cons decoded1382 (MostafaFinal.strict_of_compact code1382 adj1382 witness1382
    scaled1382 6 adjChecked1382.symm bfs1382 scores1382 margin1382)
  (scoresOn_cons decoded1383 (MostafaFinal.strict_of_compact code1383 adj1383 witness1383
    scaled1383 2 adjChecked1383.symm bfs1383 scores1383 margin1383)
  (scoresOn_cons decoded1384 (MostafaFinal.strict_of_compact code1384 adj1384 witness1384
    scaled1384 6 adjChecked1384.symm bfs1384 scores1384 margin1384)
  (scoresOn_cons decoded1385 (MostafaFinal.strict_of_compact code1385 adj1385 witness1385
    scaled1385 2 adjChecked1385.symm bfs1385 scores1385 margin1385)
  (scoresOn_cons decoded1386 (MostafaFinal.strict_of_compact code1386 adj1386 witness1386
    scaled1386 2 adjChecked1386.symm bfs1386 scores1386 margin1386)
  (scoresOn_cons decoded1387 (MostafaFinal.strict_of_compact code1387 adj1387 witness1387
    scaled1387 6 adjChecked1387.symm bfs1387 scores1387 margin1387)
  (scoresOn_cons decoded1388 (MostafaFinal.strict_of_compact code1388 adj1388 witness1388
    scaled1388 2 adjChecked1388.symm bfs1388 scores1388 margin1388)
  (scoresOn_cons decoded1389 (MostafaFinal.strict_of_compact code1389 adj1389 witness1389
    scaled1389 2 adjChecked1389.symm bfs1389 scores1389 margin1389)
  (scoresOn_cons decoded1390 (MostafaFinal.strict_of_compact code1390 adj1390 witness1390
    scaled1390 2 adjChecked1390.symm bfs1390 scores1390 margin1390)
  (scoresOn_cons decoded1391 (MostafaFinal.strict_of_compact code1391 adj1391 witness1391
    scaled1391 6 adjChecked1391.symm bfs1391 scores1391 margin1391)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1380N12
