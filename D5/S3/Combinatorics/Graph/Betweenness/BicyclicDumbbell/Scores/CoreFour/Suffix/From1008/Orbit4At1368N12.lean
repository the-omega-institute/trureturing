/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1368N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1368 through 1379. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1368N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1368 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 3, 3].get⟩

private def adj1368 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 11], [7, 10, 13], [2, 3], [2, 5], [4, 9], [8, 10], [5, 9], [4, 12], [11, 13], [5, 12]]

private def witness1368 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1368 : Vector Nat 14 := #v[0, 24, 80, 44, 53, 37, 60, 32, 18, 8, 10, 18, 8, 10]

private theorem bfs1368 : bfsCheck 14 (adjData adj1368) (witnessData witness1368) = true := Eq.refl true

private theorem scores1368 : scoresCheck 14 2 (witnessData witness1368) scaled1368.toList = true := Eq.refl true

private theorem margin1368 : marginCheck 14 (adjData adj1368) scaled1368.toList = true := Eq.refl true

private def vertices1368 : Vector code1368.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1368.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1368.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1368.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1368.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1368.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1368.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1368.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1368.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1368.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1368.extra 4))⟩]

private def edges1368 : List (code1368.Vertex × code1368.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1368.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1368.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1368.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1368.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1368.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1368.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1368.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1368.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1368.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1368.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1368.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1368.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1368.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1368.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1368.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1368.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1368.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1368.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1368.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1368.extra 4))⟩, Sum.inl 3)]

private theorem increasing1368 : MostafaCompact.increasing (vertices1368.toList.map (vertexKey code1368)) = true := Eq.refl true

private theorem verticesChecked1368 : (letI := codeOrder code1368; vertexVector code1368.Vertex) = vertices1368 :=
  vertexVector_of_increasing code1368 vertices1368 increasing1368

private theorem edgesChecked1368 : ((orderedEdges code1368) == edges1368) = true := Eq.refl true

private theorem adjRaw1368 : ((predecessorsFrom code1368 vertices1368 edges1368).toList == adj1368.toList) = true := Eq.refl true

private theorem adjChecked1368 : (letI := codeOrder code1368; indexedPredecessors code1368.graph) = adj1368 := by
  rw [← predecessorsFrom_eq, verticesChecked1368, beq_iff_eq.mp edgesChecked1368]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1368)

private theorem serial1368 : serialCode code1368 = [19, 288, 305, 563, 563] := Eq.refl [19, 288, 305, 563, 563]

private theorem decoded1368 : decodeKey 4 [19, 288, 305, 563, 563] = some code1368 := by
  rw [← serial1368]
  exact decodeKey_serial code1368 (by decide) (by decide +kernel)

private def code1369 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 0, 5].get⟩

private def adj1369 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 8, 13], [2, 3], [2, 8], [5, 7], [4, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1369 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (3, 1), (5, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1369 : Vector Nat 14 := #v[0, 24, 79, 44, 75, 43, 60, 10, 7, 31, 17, 6, 9, 23]

private theorem bfs1369 : bfsCheck 14 (adjData adj1369) (witnessData witness1369) = true := Eq.refl true

private theorem scores1369 : scoresCheck 14 2 (witnessData witness1369) scaled1369.toList = true := Eq.refl true

private theorem margin1369 : marginCheck 14 (adjData adj1369) scaled1369.toList = true := Eq.refl true

private def vertices1369 : Vector code1369.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1369.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1369.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1369.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1369.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1369.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1369.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1369.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1369.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1369.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1369.extra 4))⟩]

private def edges1369 : List (code1369.Vertex × code1369.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1369.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1369.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1369.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1369.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1369.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1369.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1369.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1369.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1369.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1369.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1369.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1369.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1369.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1369.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1369.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1369.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1369.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1369.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1369.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1369.extra 4))⟩, Sum.inl 3)]

private theorem increasing1369 : MostafaCompact.increasing (vertices1369.toList.map (vertexKey code1369)) = true := Eq.refl true

private theorem verticesChecked1369 : (letI := codeOrder code1369; vertexVector code1369.Vertex) = vertices1369 :=
  vertexVector_of_increasing code1369 vertices1369 increasing1369

private theorem edgesChecked1369 : ((orderedEdges code1369) == edges1369) = true := Eq.refl true

private theorem adjRaw1369 : ((predecessorsFrom code1369 vertices1369 edges1369).toList == adj1369.toList) = true := Eq.refl true

private theorem adjChecked1369 : (letI := codeOrder code1369; indexedPredecessors code1369.graph) = adj1369 := by
  rw [← predecessorsFrom_eq, verticesChecked1369, beq_iff_eq.mp edgesChecked1369]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1369)

private theorem serial1369 : serialCode code1369 = [19, 288, 306, 560, 565] := Eq.refl [19, 288, 306, 560, 565]

private theorem decoded1369 : decodeKey 4 [19, 288, 306, 560, 565] = some code1369 := by
  rw [← serial1369]
  exact decodeKey_serial code1369 (by decide) (by decide +kernel)

private def code1370 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 1, 4].get⟩

private def adj1370 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 10], [8, 9, 13], [2, 3], [2, 8], [5, 7], [4, 5], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1370 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1370 : Vector Nat 14 := #v[0, 24, 81, 44, 63, 31, 60, 22, 17, 18, 28, 16, 8, 12]

private theorem bfs1370 : bfsCheck 14 (adjData adj1370) (witnessData witness1370) = true := Eq.refl true

private theorem scores1370 : scoresCheck 14 2 (witnessData witness1370) scaled1370.toList = true := Eq.refl true

private theorem margin1370 : marginCheck 14 (adjData adj1370) scaled1370.toList = true := Eq.refl true

private def vertices1370 : Vector code1370.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1370.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1370.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1370.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1370.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1370.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1370.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1370.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1370.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1370.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1370.extra 4))⟩]

private def edges1370 : List (code1370.Vertex × code1370.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1370.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1370.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1370.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1370.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1370.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1370.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1370.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1370.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1370.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1370.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1370.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1370.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1370.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1370.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1370.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1370.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1370.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1370.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1370.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1370.extra 4))⟩, Sum.inl 3)]

private theorem increasing1370 : MostafaCompact.increasing (vertices1370.toList.map (vertexKey code1370)) = true := Eq.refl true

private theorem verticesChecked1370 : (letI := codeOrder code1370; vertexVector code1370.Vertex) = vertices1370 :=
  vertexVector_of_increasing code1370 vertices1370 increasing1370

private theorem edgesChecked1370 : ((orderedEdges code1370) == edges1370) = true := Eq.refl true

private theorem adjRaw1370 : ((predecessorsFrom code1370 vertices1370 edges1370).toList == adj1370.toList) = true := Eq.refl true

private theorem adjChecked1370 : (letI := codeOrder code1370; indexedPredecessors code1370.graph) = adj1370 := by
  rw [← predecessorsFrom_eq, verticesChecked1370, beq_iff_eq.mp edgesChecked1370]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1370)

private theorem serial1370 : serialCode code1370 = [19, 288, 306, 561, 564] := Eq.refl [19, 288, 306, 561, 564]

private theorem decoded1370 : decodeKey 4 [19, 288, 306, 561, 564] = some code1370 := by
  rw [← serial1370]
  exact decodeKey_serial code1370 (by decide) (by decide +kernel)

private def code1371 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 2, 3].get⟩

private def adj1371 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 11], [8, 10, 13], [2, 3], [2, 8], [5, 7], [4, 10], [5, 9], [4, 12], [11, 13], [5, 12]]

private def witness1371 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (6, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1371 : Vector Nat 14 := #v[0, 24, 82, 44, 57, 25, 60, 28, 22, 16, 8, 22, 12, 10]

private theorem bfs1371 : bfsCheck 14 (adjData adj1371) (witnessData witness1371) = true := Eq.refl true

private theorem scores1371 : scoresCheck 14 2 (witnessData witness1371) scaled1371.toList = true := Eq.refl true

private theorem margin1371 : marginCheck 14 (adjData adj1371) scaled1371.toList = true := Eq.refl true

private def vertices1371 : Vector code1371.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1371.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1371.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1371.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1371.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1371.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1371.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1371.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1371.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1371.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1371.extra 4))⟩]

private def edges1371 : List (code1371.Vertex × code1371.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1371.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1371.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1371.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1371.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1371.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1371.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1371.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1371.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1371.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1371.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1371.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1371.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1371.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1371.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1371.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1371.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1371.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1371.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1371.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1371.extra 4))⟩, Sum.inl 3)]

private theorem increasing1371 : MostafaCompact.increasing (vertices1371.toList.map (vertexKey code1371)) = true := Eq.refl true

private theorem verticesChecked1371 : (letI := codeOrder code1371; vertexVector code1371.Vertex) = vertices1371 :=
  vertexVector_of_increasing code1371 vertices1371 increasing1371

private theorem edgesChecked1371 : ((orderedEdges code1371) == edges1371) = true := Eq.refl true

private theorem adjRaw1371 : ((predecessorsFrom code1371 vertices1371 edges1371).toList == adj1371.toList) = true := Eq.refl true

private theorem adjChecked1371 : (letI := codeOrder code1371; indexedPredecessors code1371.graph) = adj1371 := by
  rw [← predecessorsFrom_eq, verticesChecked1371, beq_iff_eq.mp edgesChecked1371]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1371)

private theorem serial1371 : serialCode code1371 = [19, 288, 306, 562, 563] := Eq.refl [19, 288, 306, 562, 563]

private theorem decoded1371 : decodeKey 4 [19, 288, 306, 562, 563] = some code1371 := by
  rw [← serial1371]
  exact decodeKey_serial code1371 (by decide) (by decide +kernel)

private def code1372 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 0, 4].get⟩

private def adj1372 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 10], [4, 9, 13], [2, 3], [2, 8], [7, 9], [5, 8], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1372 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 2), (4, 1), (4, 1), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (2, 1), (5, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1372 : Vector Nat 14 := #v[0, 72, 252, 132, 218, 134, 180, 53, 29, 36, 72, 29, 17, 48]

private theorem bfs1372 : bfsCheck 14 (adjData adj1372) (witnessData witness1372) = true := Eq.refl true

private theorem scores1372 : scoresCheck 14 6 (witnessData witness1372) scaled1372.toList = true := Eq.refl true

private theorem margin1372 : marginCheck 14 (adjData adj1372) scaled1372.toList = true := Eq.refl true

private def vertices1372 : Vector code1372.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1372.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1372.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1372.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1372.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1372.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1372.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1372.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1372.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1372.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1372.extra 4))⟩]

private def edges1372 : List (code1372.Vertex × code1372.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1372.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1372.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1372.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1372.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1372.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1372.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1372.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1372.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1372.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1372.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1372.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1372.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1372.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1372.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1372.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1372.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1372.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1372.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1372.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1372.extra 4))⟩, Sum.inl 3)]

private theorem increasing1372 : MostafaCompact.increasing (vertices1372.toList.map (vertexKey code1372)) = true := Eq.refl true

private theorem verticesChecked1372 : (letI := codeOrder code1372; vertexVector code1372.Vertex) = vertices1372 :=
  vertexVector_of_increasing code1372 vertices1372 increasing1372

private theorem edgesChecked1372 : ((orderedEdges code1372) == edges1372) = true := Eq.refl true

private theorem adjRaw1372 : ((predecessorsFrom code1372 vertices1372 edges1372).toList == adj1372.toList) = true := Eq.refl true

private theorem adjChecked1372 : (letI := codeOrder code1372; indexedPredecessors code1372.graph) = adj1372 := by
  rw [← predecessorsFrom_eq, verticesChecked1372, beq_iff_eq.mp edgesChecked1372]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1372)

private theorem serial1372 : serialCode code1372 = [19, 288, 307, 560, 564] := Eq.refl [19, 288, 307, 560, 564]

private theorem decoded1372 : decodeKey 4 [19, 288, 307, 560, 564] = some code1372 := by
  rw [← serial1372]
  exact decodeKey_serial code1372 (by decide) (by decide +kernel)

private def code1373 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 1, 3].get⟩

private def adj1373 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 10, 11], [9, 10, 13], [2, 3], [2, 8], [7, 9], [5, 8], [4, 5], [4, 12], [11, 13], [5, 12]]

private def witness1373 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (6, 1), (6, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (3, 1), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1373 : Vector Nat 14 := #v[0, 24, 84, 44, 63, 27, 60, 24, 16, 12, 22, 21, 10, 9]

private theorem bfs1373 : bfsCheck 14 (adjData adj1373) (witnessData witness1373) = true := Eq.refl true

private theorem scores1373 : scoresCheck 14 2 (witnessData witness1373) scaled1373.toList = true := Eq.refl true

private theorem margin1373 : marginCheck 14 (adjData adj1373) scaled1373.toList = true := Eq.refl true

private def vertices1373 : Vector code1373.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1373.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1373.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1373.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1373.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1373.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1373.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1373.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1373.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1373.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1373.extra 4))⟩]

private def edges1373 : List (code1373.Vertex × code1373.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1373.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1373.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1373.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1373.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1373.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1373.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1373.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1373.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1373.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1373.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1373.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1373.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1373.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1373.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1373.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1373.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1373.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1373.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1373.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1373.extra 4))⟩, Sum.inl 3)]

private theorem increasing1373 : MostafaCompact.increasing (vertices1373.toList.map (vertexKey code1373)) = true := Eq.refl true

private theorem verticesChecked1373 : (letI := codeOrder code1373; vertexVector code1373.Vertex) = vertices1373 :=
  vertexVector_of_increasing code1373 vertices1373 increasing1373

private theorem edgesChecked1373 : ((orderedEdges code1373) == edges1373) = true := Eq.refl true

private theorem adjRaw1373 : ((predecessorsFrom code1373 vertices1373 edges1373).toList == adj1373.toList) = true := Eq.refl true

private theorem adjChecked1373 : (letI := codeOrder code1373; indexedPredecessors code1373.graph) = adj1373 := by
  rw [← predecessorsFrom_eq, verticesChecked1373, beq_iff_eq.mp edgesChecked1373]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1373)

private theorem serial1373 : serialCode code1373 = [19, 288, 307, 561, 563] := Eq.refl [19, 288, 307, 561, 563]

private theorem decoded1373 : decodeKey 4 [19, 288, 307, 561, 563] = some code1373 := by
  rw [← serial1373]
  exact decodeKey_serial code1373 (by decide) (by decide +kernel)

private def code1374 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 2, 2].get⟩

private def adj1374 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 10, 12], [9, 11, 13], [2, 3], [2, 8], [7, 9], [5, 8], [4, 11], [5, 10], [4, 13], [5, 12]]

private def witness1374 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (8, 3), (3, 1), (5, 1), (6, 1), (7, 1), (6, 1), (7, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (7, 3), (2, 1), (4, 1), (5, 1), (6, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 3), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (6, 3), (1, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(8, 3), (7, 3), (4, 3), (6, 3), (3, 2), (0, 1), (5, 3), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (5, 3), (0, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 3), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1374 : Vector Nat 14 := #v[0, 72, 254, 132, 176, 64, 180, 84, 60, 46, 57, 33, 57, 33]

private theorem bfs1374 : bfsCheck 14 (adjData adj1374) (witnessData witness1374) = true := Eq.refl true

private theorem scores1374 : scoresCheck 14 6 (witnessData witness1374) scaled1374.toList = true := Eq.refl true

private theorem margin1374 : marginCheck 14 (adjData adj1374) scaled1374.toList = true := Eq.refl true

private def vertices1374 : Vector code1374.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1374.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1374.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1374.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1374.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1374.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1374.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1374.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1374.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1374.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1374.extra 4))⟩]

private def edges1374 : List (code1374.Vertex × code1374.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1374.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1374.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1374.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1374.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1374.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1374.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1374.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1374.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1374.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1374.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1374.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1374.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1374.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1374.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1374.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1374.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1374.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1374.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1374.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1374.extra 4))⟩, Sum.inl 3)]

private theorem increasing1374 : MostafaCompact.increasing (vertices1374.toList.map (vertexKey code1374)) = true := Eq.refl true

private theorem verticesChecked1374 : (letI := codeOrder code1374; vertexVector code1374.Vertex) = vertices1374 :=
  vertexVector_of_increasing code1374 vertices1374 increasing1374

private theorem edgesChecked1374 : ((orderedEdges code1374) == edges1374) = true := Eq.refl true

private theorem adjRaw1374 : ((predecessorsFrom code1374 vertices1374 edges1374).toList == adj1374.toList) = true := Eq.refl true

private theorem adjChecked1374 : (letI := codeOrder code1374; indexedPredecessors code1374.graph) = adj1374 := by
  rw [← predecessorsFrom_eq, verticesChecked1374, beq_iff_eq.mp edgesChecked1374]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1374)

private theorem serial1374 : serialCode code1374 = [19, 288, 307, 562, 562] := Eq.refl [19, 288, 307, 562, 562]

private theorem decoded1374 : decodeKey 4 [19, 288, 307, 562, 562] = some code1374 := by
  rw [← serial1374]
  exact decodeKey_serial code1374 (by decide) (by decide +kernel)

private def code1375 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 4, 0, 3].get⟩

private def adj1375 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 11], [4, 10, 13], [2, 3], [2, 8], [7, 9], [8, 10], [5, 9], [4, 12], [11, 13], [5, 12]]

private def witness1375 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1375 : Vector Nat 14 := #v[0, 24, 87, 44, 67, 43, 60, 25, 14, 9, 15, 15, 2, 7]

private theorem bfs1375 : bfsCheck 14 (adjData adj1375) (witnessData witness1375) = true := Eq.refl true

private theorem scores1375 : scoresCheck 14 2 (witnessData witness1375) scaled1375.toList = true := Eq.refl true

private theorem margin1375 : marginCheck 14 (adjData adj1375) scaled1375.toList = true := Eq.refl true

private def vertices1375 : Vector code1375.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1375.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1375.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1375.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1375.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1375.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1375.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1375.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1375.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1375.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1375.extra 4))⟩]

private def edges1375 : List (code1375.Vertex × code1375.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1375.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1375.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1375.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1375.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1375.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1375.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1375.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1375.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1375.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1375.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1375.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1375.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1375.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1375.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1375.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1375.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1375.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1375.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1375.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1375.extra 4))⟩, Sum.inl 3)]

private theorem increasing1375 : MostafaCompact.increasing (vertices1375.toList.map (vertexKey code1375)) = true := Eq.refl true

private theorem verticesChecked1375 : (letI := codeOrder code1375; vertexVector code1375.Vertex) = vertices1375 :=
  vertexVector_of_increasing code1375 vertices1375 increasing1375

private theorem edgesChecked1375 : ((orderedEdges code1375) == edges1375) = true := Eq.refl true

private theorem adjRaw1375 : ((predecessorsFrom code1375 vertices1375 edges1375).toList == adj1375.toList) = true := Eq.refl true

private theorem adjChecked1375 : (letI := codeOrder code1375; indexedPredecessors code1375.graph) = adj1375 := by
  rw [← predecessorsFrom_eq, verticesChecked1375, beq_iff_eq.mp edgesChecked1375]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1375)

private theorem serial1375 : serialCode code1375 = [19, 288, 308, 560, 563] := Eq.refl [19, 288, 308, 560, 563]

private theorem decoded1375 : decodeKey 4 [19, 288, 308, 560, 563] = some code1375 := by
  rw [← serial1375]
  exact decodeKey_serial code1375 (by decide) (by decide +kernel)

private def code1376 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 4, 1, 2].get⟩

private def adj1376 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 11, 12], [10, 11, 13], [2, 3], [2, 8], [7, 9], [8, 10], [5, 9], [4, 5], [4, 13], [5, 12]]

private def witness1376 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (6, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (5, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1376 : Vector Nat 14 := #v[0, 24, 87, 44, 57, 25, 60, 31, 21, 15, 15, 21, 14, 6]

private theorem bfs1376 : bfsCheck 14 (adjData adj1376) (witnessData witness1376) = true := Eq.refl true

private theorem scores1376 : scoresCheck 14 2 (witnessData witness1376) scaled1376.toList = true := Eq.refl true

private theorem margin1376 : marginCheck 14 (adjData adj1376) scaled1376.toList = true := Eq.refl true

private def vertices1376 : Vector code1376.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1376.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1376.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1376.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1376.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1376.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1376.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1376.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1376.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1376.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1376.extra 4))⟩]

private def edges1376 : List (code1376.Vertex × code1376.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1376.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1376.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1376.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1376.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1376.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1376.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1376.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1376.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1376.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1376.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1376.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1376.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1376.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1376.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1376.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1376.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1376.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1376.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1376.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1376.extra 4))⟩, Sum.inl 3)]

private theorem increasing1376 : MostafaCompact.increasing (vertices1376.toList.map (vertexKey code1376)) = true := Eq.refl true

private theorem verticesChecked1376 : (letI := codeOrder code1376; vertexVector code1376.Vertex) = vertices1376 :=
  vertexVector_of_increasing code1376 vertices1376 increasing1376

private theorem edgesChecked1376 : ((orderedEdges code1376) == edges1376) = true := Eq.refl true

private theorem adjRaw1376 : ((predecessorsFrom code1376 vertices1376 edges1376).toList == adj1376.toList) = true := Eq.refl true

private theorem adjChecked1376 : (letI := codeOrder code1376; indexedPredecessors code1376.graph) = adj1376 := by
  rw [← predecessorsFrom_eq, verticesChecked1376, beq_iff_eq.mp edgesChecked1376]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1376)

private theorem serial1376 : serialCode code1376 = [19, 288, 308, 561, 562] := Eq.refl [19, 288, 308, 561, 562]

private theorem decoded1376 : decodeKey 4 [19, 288, 308, 561, 562] = some code1376 := by
  rw [← serial1376]
  exact decodeKey_serial code1376 (by decide) (by decide +kernel)

private def code1377 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 5, 0, 2].get⟩

private def adj1377 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 12], [4, 11, 13], [2, 3], [2, 8], [7, 9], [8, 10], [9, 11], [5, 10], [4, 13], [5, 12]]

private def witness1377 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (2, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 2), (3, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (1, 1), (4, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1377 : Vector Nat 14 := #v[0, 72, 267, 132, 182, 122, 180, 99, 65, 41, 39, 63, 23, 11]

private theorem bfs1377 : bfsCheck 14 (adjData adj1377) (witnessData witness1377) = true := Eq.refl true

private theorem scores1377 : scoresCheck 14 6 (witnessData witness1377) scaled1377.toList = true := Eq.refl true

private theorem margin1377 : marginCheck 14 (adjData adj1377) scaled1377.toList = true := Eq.refl true

private def vertices1377 : Vector code1377.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1377.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1377.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1377.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1377.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1377.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1377.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1377.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1377.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1377.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1377.extra 4))⟩]

private def edges1377 : List (code1377.Vertex × code1377.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1377.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1377.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1377.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1377.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1377.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1377.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1377.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1377.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1377.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1377.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1377.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1377.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1377.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1377.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1377.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1377.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1377.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1377.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1377.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1377.extra 4))⟩, Sum.inl 3)]

private theorem increasing1377 : MostafaCompact.increasing (vertices1377.toList.map (vertexKey code1377)) = true := Eq.refl true

private theorem verticesChecked1377 : (letI := codeOrder code1377; vertexVector code1377.Vertex) = vertices1377 :=
  vertexVector_of_increasing code1377 vertices1377 increasing1377

private theorem edgesChecked1377 : ((orderedEdges code1377) == edges1377) = true := Eq.refl true

private theorem adjRaw1377 : ((predecessorsFrom code1377 vertices1377 edges1377).toList == adj1377.toList) = true := Eq.refl true

private theorem adjChecked1377 : (letI := codeOrder code1377; indexedPredecessors code1377.graph) = adj1377 := by
  rw [← predecessorsFrom_eq, verticesChecked1377, beq_iff_eq.mp edgesChecked1377]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1377)

private theorem serial1377 : serialCode code1377 = [19, 288, 309, 560, 562] := Eq.refl [19, 288, 309, 560, 562]

private theorem decoded1377 : decodeKey 4 [19, 288, 309, 560, 562] = some code1377 := by
  rw [← serial1377]
  exact decodeKey_serial code1377 (by decide) (by decide +kernel)

private def code1378 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 5, 1, 1].get⟩

private def adj1378 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 11, 13], [11, 12, 13], [2, 3], [2, 8], [7, 9], [8, 10], [9, 12], [4, 5], [5, 10], [4, 5]]

private def witness1378 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (6, 1), (8, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (7, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (6, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (0, 1), (4, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 2), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled1378 : Vector Nat 14 := #v[0, 24, 88, 44, 51, 27, 60, 38, 28, 20, 14, 14, 16, 14]

private theorem bfs1378 : bfsCheck 14 (adjData adj1378) (witnessData witness1378) = true := Eq.refl true

private theorem scores1378 : scoresCheck 14 2 (witnessData witness1378) scaled1378.toList = true := Eq.refl true

private theorem margin1378 : marginCheck 14 (adjData adj1378) scaled1378.toList = true := Eq.refl true

private def vertices1378 : Vector code1378.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1378.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1378.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1378.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1378.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1378.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1378.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1378.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1378.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1378.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1378.extra 4))⟩]

private def edges1378 : List (code1378.Vertex × code1378.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1378.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1378.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1378.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1378.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1378.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1378.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1378.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1378.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1378.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1378.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1378.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1378.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1378.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1378.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1378.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1378.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1378.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1378.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1378.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1378.extra 4))⟩, Sum.inl 3)]

private theorem increasing1378 : MostafaCompact.increasing (vertices1378.toList.map (vertexKey code1378)) = true := Eq.refl true

private theorem verticesChecked1378 : (letI := codeOrder code1378; vertexVector code1378.Vertex) = vertices1378 :=
  vertexVector_of_increasing code1378 vertices1378 increasing1378

private theorem edgesChecked1378 : ((orderedEdges code1378) == edges1378) = true := Eq.refl true

private theorem adjRaw1378 : ((predecessorsFrom code1378 vertices1378 edges1378).toList == adj1378.toList) = true := Eq.refl true

private theorem adjChecked1378 : (letI := codeOrder code1378; indexedPredecessors code1378.graph) = adj1378 := by
  rw [← predecessorsFrom_eq, verticesChecked1378, beq_iff_eq.mp edgesChecked1378]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1378)

private theorem serial1378 : serialCode code1378 = [19, 288, 309, 561, 561] := Eq.refl [19, 288, 309, 561, 561]

private theorem decoded1378 : decodeKey 4 [19, 288, 309, 561, 561] = some code1378 := by
  rw [← serial1378]
  exact decodeKey_serial code1378 (by decide) (by decide +kernel)

private def code1379 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 0, 5].get⟩

private def adj1379 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 8, 13], [2, 3], [2, 6], [4, 10], [9, 11], [10, 12], [11, 13], [6, 12]]

private def witness1379 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 1), (3, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (3, 1), (4, 1), (3, 1), (6, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1379 : Vector Nat 14 := #v[0, 24, 74, 44, 47, 35, 47, 60, 35, 27, 13, 6, 13, 27]

private theorem bfs1379 : bfsCheck 14 (adjData adj1379) (witnessData witness1379) = true := Eq.refl true

private theorem scores1379 : scoresCheck 14 2 (witnessData witness1379) scaled1379.toList = true := Eq.refl true

private theorem margin1379 : marginCheck 14 (adjData adj1379) scaled1379.toList = true := Eq.refl true

private def vertices1379 : Vector code1379.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1379.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1379.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1379.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1379.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1379.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1379.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1379.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1379.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1379.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1379.extra 4))⟩]

private def edges1379 : List (code1379.Vertex × code1379.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1379.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1379.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1379.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1379.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1379.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1379.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1379.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1379.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1379.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1379.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1379.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1379.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1379.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1379.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1379.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1379.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1379.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1379.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1379.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1379.extra 4))⟩, Sum.inl 3)]

private theorem increasing1379 : MostafaCompact.increasing (vertices1379.toList.map (vertexKey code1379)) = true := Eq.refl true

private theorem verticesChecked1379 : (letI := codeOrder code1379; vertexVector code1379.Vertex) = vertices1379 :=
  vertexVector_of_increasing code1379 vertices1379 increasing1379

private theorem edgesChecked1379 : ((orderedEdges code1379) == edges1379) = true := Eq.refl true

private theorem adjRaw1379 : ((predecessorsFrom code1379 vertices1379 edges1379).toList == adj1379.toList) = true := Eq.refl true

private theorem adjChecked1379 : (letI := codeOrder code1379; indexedPredecessors code1379.graph) = adj1379 := by
  rw [← predecessorsFrom_eq, verticesChecked1379, beq_iff_eq.mp edgesChecked1379]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1379)

private theorem serial1379 : serialCode code1379 = [19, 289, 305, 560, 565] := Eq.refl [19, 289, 305, 560, 565]

private theorem decoded1379 : decodeKey 4 [19, 289, 305, 560, 565] = some code1379 := by
  rw [← serial1379]
  exact decodeKey_serial code1379 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1368).take 12 = [[19, 288, 305, 563, 563], [19, 288, 306, 560, 565], [19, 288, 306, 561, 564], [19, 288, 306, 562, 563], [19, 288, 307, 560, 564], [19, 288, 307, 561, 563], [19, 288, 307, 562, 562], [19, 288, 308, 560, 563], [19, 288, 308, 561, 562], [19, 288, 309, 560, 562], [19, 288, 309, 561, 561], [19, 289, 305, 560, 565]] :=
  Eq.refl [[19, 288, 305, 563, 563], [19, 288, 306, 560, 565], [19, 288, 306, 561, 564], [19, 288, 306, 562, 563], [19, 288, 307, 560, 564], [19, 288, 307, 561, 563], [19, 288, 307, 562, 562], [19, 288, 308, 560, 563], [19, 288, 308, 561, 562], [19, 288, 309, 560, 562], [19, 288, 309, 561, 561], [19, 289, 305, 560, 565]]

theorem slice1368 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1368 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1368 (MostafaFinal.strict_of_compact code1368 adj1368 witness1368
    scaled1368 2 adjChecked1368.symm bfs1368 scores1368 margin1368)
  (scoresOn_cons decoded1369 (MostafaFinal.strict_of_compact code1369 adj1369 witness1369
    scaled1369 2 adjChecked1369.symm bfs1369 scores1369 margin1369)
  (scoresOn_cons decoded1370 (MostafaFinal.strict_of_compact code1370 adj1370 witness1370
    scaled1370 2 adjChecked1370.symm bfs1370 scores1370 margin1370)
  (scoresOn_cons decoded1371 (MostafaFinal.strict_of_compact code1371 adj1371 witness1371
    scaled1371 2 adjChecked1371.symm bfs1371 scores1371 margin1371)
  (scoresOn_cons decoded1372 (MostafaFinal.strict_of_compact code1372 adj1372 witness1372
    scaled1372 6 adjChecked1372.symm bfs1372 scores1372 margin1372)
  (scoresOn_cons decoded1373 (MostafaFinal.strict_of_compact code1373 adj1373 witness1373
    scaled1373 2 adjChecked1373.symm bfs1373 scores1373 margin1373)
  (scoresOn_cons decoded1374 (MostafaFinal.strict_of_compact code1374 adj1374 witness1374
    scaled1374 6 adjChecked1374.symm bfs1374 scores1374 margin1374)
  (scoresOn_cons decoded1375 (MostafaFinal.strict_of_compact code1375 adj1375 witness1375
    scaled1375 2 adjChecked1375.symm bfs1375 scores1375 margin1375)
  (scoresOn_cons decoded1376 (MostafaFinal.strict_of_compact code1376 adj1376 witness1376
    scaled1376 2 adjChecked1376.symm bfs1376 scores1376 margin1376)
  (scoresOn_cons decoded1377 (MostafaFinal.strict_of_compact code1377 adj1377 witness1377
    scaled1377 6 adjChecked1377.symm bfs1377 scores1377 margin1377)
  (scoresOn_cons decoded1378 (MostafaFinal.strict_of_compact code1378 adj1378 witness1378
    scaled1378 2 adjChecked1378.symm bfs1378 scores1378 margin1378)
  (scoresOn_cons decoded1379 (MostafaFinal.strict_of_compact code1379 adj1379 witness1379
    scaled1379 2 adjChecked1379.symm bfs1379 scores1379 margin1379)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1368N12
