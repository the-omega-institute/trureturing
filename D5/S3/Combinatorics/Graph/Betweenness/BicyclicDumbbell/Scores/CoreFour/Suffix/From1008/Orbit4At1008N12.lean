/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1008N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1008 through 1019. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1008N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1008 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 2, 2].get⟩

private def adj1008 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 8, 11], [9, 10, 12], [1, 5], [4, 6], [5, 7], [6, 10], [2, 9], [3, 8], [3, 7], [2, 12], [3, 11]]

private def witness1008 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (6, 3), (3, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (5, 3), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 3), (1, 1), (2, 1), (4, 2), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 3), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (5, 3), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 3), (5, 3), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1008 : Vector Nat 13 := #v[0, 138, 132, 102, 78, 62, 56, 60, 50, 44, 72, 50, 44]

private theorem bfs1008 : bfsCheck 13 (adjData adj1008) (witnessData witness1008) = true := Eq.refl true

private theorem scores1008 : scoresCheck 13 6 (witnessData witness1008) scaled1008.toList = true := Eq.refl true

private theorem margin1008 : marginCheck 13 (adjData adj1008) scaled1008.toList = true := Eq.refl true

private def vertices1008 : Vector code1008.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1008.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1008.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1008.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1008.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1008.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1008.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1008.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1008.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1008.extra 4))⟩]

private def edges1008 : List (code1008.Vertex × code1008.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1008.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1008.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1008.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1008.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1008.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1008.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1008.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1008.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1008.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1008.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1008.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1008.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1008.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1008.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1008.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1008.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1008.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1008.extra 4))⟩, Sum.inl 3)]

private theorem increasing1008 : MostafaCompact.increasing (vertices1008.toList.map (vertexKey code1008)) = true := Eq.refl true

private theorem verticesChecked1008 : (letI := codeOrder code1008; vertexVector code1008.Vertex) = vertices1008 :=
  vertexVector_of_increasing code1008 vertices1008 increasing1008

private theorem edgesChecked1008 : ((orderedEdges code1008) == edges1008) = true := Eq.refl true

private theorem adjRaw1008 : ((predecessorsFrom code1008 vertices1008 edges1008).toList == adj1008.toList) = true := Eq.refl true

private theorem adjChecked1008 : (letI := codeOrder code1008; indexedPredecessors code1008.graph) = adj1008 := by
  rw [← predecessorsFrom_eq, verticesChecked1008, beq_iff_eq.mp edgesChecked1008]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1008)

private theorem serial1008 : serialCode code1008 = [16, 288, 309, 562, 562] := Eq.refl [16, 288, 309, 562, 562]

private theorem decoded1008 : decodeKey 4 [16, 288, 309, 562, 562] = some code1008 := by
  rw [← serial1008]
  exact decodeKey_serial code1008 (by decide) (by decide +kernel)

private def code1009 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 0, 3].get⟩

private def adj1009 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 11, 12], [1, 5], [4, 6], [5, 7], [6, 8], [7, 12], [2, 10], [9, 11], [3, 10], [3, 8]]

private def witness1009 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1009 : Vector Nat 13 := #v[0, 49, 53, 47, 27, 19, 14, 15, 21, 11, 2, 9, 29]

private theorem bfs1009 : bfsCheck 13 (adjData adj1009) (witnessData witness1009) = true := Eq.refl true

private theorem scores1009 : scoresCheck 13 2 (witnessData witness1009) scaled1009.toList = true := Eq.refl true

private theorem margin1009 : marginCheck 13 (adjData adj1009) scaled1009.toList = true := Eq.refl true

private def vertices1009 : Vector code1009.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1009.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1009.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1009.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1009.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1009.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1009.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1009.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1009.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1009.extra 2))⟩]

private def edges1009 : List (code1009.Vertex × code1009.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1009.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1009.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1009.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1009.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1009.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1009.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1009.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1009.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1009.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1009.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1009.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1009.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1009.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1009.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1009.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1009.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1009.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1009.extra 4))⟩, Sum.inl 3)]

private theorem increasing1009 : MostafaCompact.increasing (vertices1009.toList.map (vertexKey code1009)) = true := Eq.refl true

private theorem verticesChecked1009 : (letI := codeOrder code1009; vertexVector code1009.Vertex) = vertices1009 :=
  vertexVector_of_increasing code1009 vertices1009 increasing1009

private theorem edgesChecked1009 : ((orderedEdges code1009) == edges1009) = true := Eq.refl true

private theorem adjRaw1009 : ((predecessorsFrom code1009 vertices1009 edges1009).toList == adj1009.toList) = true := Eq.refl true

private theorem adjChecked1009 : (letI := codeOrder code1009; indexedPredecessors code1009.graph) = adj1009 := by
  rw [← predecessorsFrom_eq, verticesChecked1009, beq_iff_eq.mp edgesChecked1009]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1009)

private theorem serial1009 : serialCode code1009 = [16, 288, 310, 560, 563] := Eq.refl [16, 288, 310, 560, 563]

private theorem decoded1009 : decodeKey 4 [16, 288, 310, 560, 563] = some code1009 := by
  rw [← serial1009]
  exact decodeKey_serial code1009 (by decide) (by decide +kernel)

private def code1010 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 1, 2].get⟩

private def adj1010 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 11, 12], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 12], [2, 11], [3, 10], [3, 9]]

private def witness1010 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1010 : Vector Nat 13 := #v[0, 48, 43, 35, 29, 23, 19, 19, 21, 22, 10, 8, 27]

private theorem bfs1010 : bfsCheck 13 (adjData adj1010) (witnessData witness1010) = true := Eq.refl true

private theorem scores1010 : scoresCheck 13 2 (witnessData witness1010) scaled1010.toList = true := Eq.refl true

private theorem margin1010 : marginCheck 13 (adjData adj1010) scaled1010.toList = true := Eq.refl true

private def vertices1010 : Vector code1010.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1010.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1010.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1010.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1010.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1010.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1010.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1010.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1010.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1010.extra 2))⟩]

private def edges1010 : List (code1010.Vertex × code1010.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1010.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1010.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1010.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1010.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1010.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1010.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1010.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1010.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1010.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1010.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1010.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1010.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1010.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1010.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1010.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1010.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1010.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1010.extra 4))⟩, Sum.inl 3)]

private theorem increasing1010 : MostafaCompact.increasing (vertices1010.toList.map (vertexKey code1010)) = true := Eq.refl true

private theorem verticesChecked1010 : (letI := codeOrder code1010; vertexVector code1010.Vertex) = vertices1010 :=
  vertexVector_of_increasing code1010 vertices1010 increasing1010

private theorem edgesChecked1010 : ((orderedEdges code1010) == edges1010) = true := Eq.refl true

private theorem adjRaw1010 : ((predecessorsFrom code1010 vertices1010 edges1010).toList == adj1010.toList) = true := Eq.refl true

private theorem adjChecked1010 : (letI := codeOrder code1010; indexedPredecessors code1010.graph) = adj1010 := by
  rw [← predecessorsFrom_eq, verticesChecked1010, beq_iff_eq.mp edgesChecked1010]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1010)

private theorem serial1010 : serialCode code1010 = [16, 288, 310, 561, 562] := Eq.refl [16, 288, 310, 561, 562]

private theorem decoded1010 : decodeKey 4 [16, 288, 310, 561, 562] = some code1010 := by
  rw [← serial1010]
  exact decodeKey_serial code1010 (by decide) (by decide +kernel)

private def code1011 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 7, 0, 2].get⟩

private def adj1011 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 10, 12], [1, 5], [4, 6], [5, 7], [6, 8], [7, 11], [2, 10], [3, 9], [8, 12], [3, 11]]

private def witness1011 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (3, 1), (4, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 3), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 3), (5, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (0, 1), (1, 1), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1011 : Vector Nat 13 := #v[0, 150, 143, 128, 93, 75, 59, 53, 60, 17, 14, 75, 93]

private theorem bfs1011 : bfsCheck 13 (adjData adj1011) (witnessData witness1011) = true := Eq.refl true

private theorem scores1011 : scoresCheck 13 6 (witnessData witness1011) scaled1011.toList = true := Eq.refl true

private theorem margin1011 : marginCheck 13 (adjData adj1011) scaled1011.toList = true := Eq.refl true

private def vertices1011 : Vector code1011.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1011.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1011.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1011.extra 2))⟩]

private def edges1011 : List (code1011.Vertex × code1011.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1011.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1011.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1011.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1011.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1011.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1011.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1011.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1011.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1011.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1011.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1011.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1011.extra 4))⟩, Sum.inl 3)]

private theorem increasing1011 : MostafaCompact.increasing (vertices1011.toList.map (vertexKey code1011)) = true := Eq.refl true

private theorem verticesChecked1011 : (letI := codeOrder code1011; vertexVector code1011.Vertex) = vertices1011 :=
  vertexVector_of_increasing code1011 vertices1011 increasing1011

private theorem edgesChecked1011 : ((orderedEdges code1011) == edges1011) = true := Eq.refl true

private theorem adjRaw1011 : ((predecessorsFrom code1011 vertices1011 edges1011).toList == adj1011.toList) = true := Eq.refl true

private theorem adjChecked1011 : (letI := codeOrder code1011; indexedPredecessors code1011.graph) = adj1011 := by
  rw [← predecessorsFrom_eq, verticesChecked1011, beq_iff_eq.mp edgesChecked1011]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1011)

private theorem serial1011 : serialCode code1011 = [16, 288, 311, 560, 562] := Eq.refl [16, 288, 311, 560, 562]

private theorem decoded1011 : decodeKey 4 [16, 288, 311, 560, 562] = some code1011 := by
  rw [← serial1011]
  exact decodeKey_serial code1011 (by decide) (by decide +kernel)

private def code1012 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 7, 1, 1].get⟩

private def adj1012 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 10, 12], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 11], [2, 3], [9, 12], [3, 11]]

private def witness1012 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 1), (3, 1), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 1), (2, 1), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 2), (1, 1), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (4, 2), (5, 2), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1012 : Vector Nat 13 := #v[0, 48, 39, 33, 32, 28, 24, 22, 13, 22, 13, 24, 28]

private theorem bfs1012 : bfsCheck 13 (adjData adj1012) (witnessData witness1012) = true := Eq.refl true

private theorem scores1012 : scoresCheck 13 2 (witnessData witness1012) scaled1012.toList = true := Eq.refl true

private theorem margin1012 : marginCheck 13 (adjData adj1012) scaled1012.toList = true := Eq.refl true

private def vertices1012 : Vector code1012.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1012.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1012.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1012.extra 2))⟩]

private def edges1012 : List (code1012.Vertex × code1012.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1012.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1012.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1012.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1012.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1012.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1012.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1012.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1012.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1012.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1012.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1012.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1012.extra 4))⟩, Sum.inl 3)]

private theorem increasing1012 : MostafaCompact.increasing (vertices1012.toList.map (vertexKey code1012)) = true := Eq.refl true

private theorem verticesChecked1012 : (letI := codeOrder code1012; vertexVector code1012.Vertex) = vertices1012 :=
  vertexVector_of_increasing code1012 vertices1012 increasing1012

private theorem edgesChecked1012 : ((orderedEdges code1012) == edges1012) = true := Eq.refl true

private theorem adjRaw1012 : ((predecessorsFrom code1012 vertices1012 edges1012).toList == adj1012.toList) = true := Eq.refl true

private theorem adjChecked1012 : (letI := codeOrder code1012; indexedPredecessors code1012.graph) = adj1012 := by
  rw [← predecessorsFrom_eq, verticesChecked1012, beq_iff_eq.mp edgesChecked1012]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1012)

private theorem serial1012 : serialCode code1012 = [16, 288, 311, 561, 561] := Eq.refl [16, 288, 311, 561, 561]

private theorem decoded1012 : decodeKey 4 [16, 288, 311, 561, 561] = some code1012 := by
  rw [← serial1012]
  exact decodeKey_serial code1012 (by decide) (by decide +kernel)

private def code1013 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 0, 7].get⟩

private def adj1013 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 5, 12], [1, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1013 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1013 : Vector Nat 13 := #v[0, 24, 48, 18, 48, 18, 32, 24, 16, 12, 16, 24, 32]

private theorem bfs1013 : bfsCheck 13 (adjData adj1013) (witnessData witness1013) = true := Eq.refl true

private theorem scores1013 : scoresCheck 13 2 (witnessData witness1013) scaled1013.toList = true := Eq.refl true

private theorem margin1013 : marginCheck 13 (adjData adj1013) scaled1013.toList = true := Eq.refl true

private def vertices1013 : Vector code1013.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1013.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1013.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1013.extra 4))⟩]

private def edges1013 : List (code1013.Vertex × code1013.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1013.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1013.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1013.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1013.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1013.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1013.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1013.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1013.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1013.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1013.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1013.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1013.extra 4))⟩, Sum.inl 3)]

private theorem increasing1013 : MostafaCompact.increasing (vertices1013.toList.map (vertexKey code1013)) = true := Eq.refl true

private theorem verticesChecked1013 : (letI := codeOrder code1013; vertexVector code1013.Vertex) = vertices1013 :=
  vertexVector_of_increasing code1013 vertices1013 increasing1013

private theorem edgesChecked1013 : ((orderedEdges code1013) == edges1013) = true := Eq.refl true

private theorem adjRaw1013 : ((predecessorsFrom code1013 vertices1013 edges1013).toList == adj1013.toList) = true := Eq.refl true

private theorem adjChecked1013 : (letI := codeOrder code1013; indexedPredecessors code1013.graph) = adj1013 := by
  rw [← predecessorsFrom_eq, verticesChecked1013, beq_iff_eq.mp edgesChecked1013]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1013)

private theorem serial1013 : serialCode code1013 = [16, 289, 305, 560, 567] := Eq.refl [16, 289, 305, 560, 567]

private theorem decoded1013 : decodeKey 4 [16, 289, 305, 560, 567] = some code1013 := by
  rw [← serial1013]
  exact decodeKey_serial code1013 (by decide) (by decide +kernel)

private def code1014 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 1, 6].get⟩

private def adj1014 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [5, 6, 12], [1, 4], [2, 4], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1014 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1014 : Vector Nat 13 := #v[0, 30, 43, 21, 43, 21, 18, 28, 20, 14, 14, 20, 28]

private theorem bfs1014 : bfsCheck 13 (adjData adj1014) (witnessData witness1014) = true := Eq.refl true

private theorem scores1014 : scoresCheck 13 2 (witnessData witness1014) scaled1014.toList = true := Eq.refl true

private theorem margin1014 : marginCheck 13 (adjData adj1014) scaled1014.toList = true := Eq.refl true

private def vertices1014 : Vector code1014.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1014.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1014.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1014.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1014.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1014.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1014.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1014.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1014.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1014.extra 4))⟩]

private def edges1014 : List (code1014.Vertex × code1014.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1014.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1014.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1014.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1014.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1014.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1014.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1014.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1014.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1014.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1014.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1014.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1014.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1014.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1014.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1014.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1014.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1014.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1014.extra 4))⟩, Sum.inl 3)]

private theorem increasing1014 : MostafaCompact.increasing (vertices1014.toList.map (vertexKey code1014)) = true := Eq.refl true

private theorem verticesChecked1014 : (letI := codeOrder code1014; vertexVector code1014.Vertex) = vertices1014 :=
  vertexVector_of_increasing code1014 vertices1014 increasing1014

private theorem edgesChecked1014 : ((orderedEdges code1014) == edges1014) = true := Eq.refl true

private theorem adjRaw1014 : ((predecessorsFrom code1014 vertices1014 edges1014).toList == adj1014.toList) = true := Eq.refl true

private theorem adjChecked1014 : (letI := codeOrder code1014; indexedPredecessors code1014.graph) = adj1014 := by
  rw [← predecessorsFrom_eq, verticesChecked1014, beq_iff_eq.mp edgesChecked1014]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1014)

private theorem serial1014 : serialCode code1014 = [16, 289, 305, 561, 566] := Eq.refl [16, 289, 305, 561, 566]

private theorem decoded1014 : decodeKey 4 [16, 289, 305, 561, 566] = some code1014 := by
  rw [← serial1014]
  exact decodeKey_serial code1014 (by decide) (by decide +kernel)

private def code1015 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 2, 5].get⟩

private def adj1015 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 7, 12], [1, 4], [2, 7], [4, 6], [2, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1015 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1015 : Vector Nat 13 := #v[0, 34, 40, 23, 40, 23, 14, 14, 24, 17, 14, 17, 24]

private theorem bfs1015 : bfsCheck 13 (adjData adj1015) (witnessData witness1015) = true := Eq.refl true

private theorem scores1015 : scoresCheck 13 2 (witnessData witness1015) scaled1015.toList = true := Eq.refl true

private theorem margin1015 : marginCheck 13 (adjData adj1015) scaled1015.toList = true := Eq.refl true

private def vertices1015 : Vector code1015.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1015.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1015.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1015.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1015.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1015.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1015.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1015.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1015.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1015.extra 4))⟩]

private def edges1015 : List (code1015.Vertex × code1015.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1015.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1015.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1015.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1015.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1015.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1015.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1015.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1015.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1015.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1015.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1015.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1015.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1015.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1015.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1015.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1015.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1015.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1015.extra 4))⟩, Sum.inl 3)]

private theorem increasing1015 : MostafaCompact.increasing (vertices1015.toList.map (vertexKey code1015)) = true := Eq.refl true

private theorem verticesChecked1015 : (letI := codeOrder code1015; vertexVector code1015.Vertex) = vertices1015 :=
  vertexVector_of_increasing code1015 vertices1015 increasing1015

private theorem edgesChecked1015 : ((orderedEdges code1015) == edges1015) = true := Eq.refl true

private theorem adjRaw1015 : ((predecessorsFrom code1015 vertices1015 edges1015).toList == adj1015.toList) = true := Eq.refl true

private theorem adjChecked1015 : (letI := codeOrder code1015; indexedPredecessors code1015.graph) = adj1015 := by
  rw [← predecessorsFrom_eq, verticesChecked1015, beq_iff_eq.mp edgesChecked1015]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1015)

private theorem serial1015 : serialCode code1015 = [16, 289, 305, 562, 565] := Eq.refl [16, 289, 305, 562, 565]

private theorem decoded1015 : decodeKey 4 [16, 289, 305, 562, 565] = some code1015 := by
  rw [← serial1015]
  exact decodeKey_serial code1015 (by decide) (by decide +kernel)

private def code1016 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 3, 4].get⟩

private def adj1016 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 6, 9], [1, 2], [5, 8, 12], [1, 4], [2, 7], [6, 8], [4, 7], [2, 10], [9, 11], [10, 12], [4, 11]]

private def witness1016 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1016 : Vector Nat 13 := #v[0, 35, 40, 24, 40, 24, 16, 13, 16, 20, 14, 14, 20]

private theorem bfs1016 : bfsCheck 13 (adjData adj1016) (witnessData witness1016) = true := Eq.refl true

private theorem scores1016 : scoresCheck 13 2 (witnessData witness1016) scaled1016.toList = true := Eq.refl true

private theorem margin1016 : marginCheck 13 (adjData adj1016) scaled1016.toList = true := Eq.refl true

private def vertices1016 : Vector code1016.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1016.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1016.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1016.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1016.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1016.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1016.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1016.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1016.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1016.extra 4))⟩]

private def edges1016 : List (code1016.Vertex × code1016.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1016.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1016.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1016.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1016.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1016.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1016.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1016.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1016.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1016.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1016.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1016.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1016.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1016.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1016.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1016.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1016.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1016.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1016.extra 4))⟩, Sum.inl 3)]

private theorem increasing1016 : MostafaCompact.increasing (vertices1016.toList.map (vertexKey code1016)) = true := Eq.refl true

private theorem verticesChecked1016 : (letI := codeOrder code1016; vertexVector code1016.Vertex) = vertices1016 :=
  vertexVector_of_increasing code1016 vertices1016 increasing1016

private theorem edgesChecked1016 : ((orderedEdges code1016) == edges1016) = true := Eq.refl true

private theorem adjRaw1016 : ((predecessorsFrom code1016 vertices1016 edges1016).toList == adj1016.toList) = true := Eq.refl true

private theorem adjChecked1016 : (letI := codeOrder code1016; indexedPredecessors code1016.graph) = adj1016 := by
  rw [← predecessorsFrom_eq, verticesChecked1016, beq_iff_eq.mp edgesChecked1016]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1016)

private theorem serial1016 : serialCode code1016 = [16, 289, 305, 563, 564] := Eq.refl [16, 289, 305, 563, 564]

private theorem decoded1016 : decodeKey 4 [16, 289, 305, 563, 564] = some code1016 := by
  rw [← serial1016]
  exact decodeKey_serial code1016 (by decide) (by decide +kernel)

private def code1017 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 0, 6].get⟩

private def adj1017 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 6, 12], [1, 6], [4, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1017 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (6, 3), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 3), (6, 3), (4, 2), (5, 2), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1017 : Vector Nat 13 := #v[0, 86, 165, 85, 150, 37, 59, 89, 59, 34, 32, 55, 85]

private theorem bfs1017 : bfsCheck 13 (adjData adj1017) (witnessData witness1017) = true := Eq.refl true

private theorem scores1017 : scoresCheck 13 6 (witnessData witness1017) scaled1017.toList = true := Eq.refl true

private theorem margin1017 : marginCheck 13 (adjData adj1017) scaled1017.toList = true := Eq.refl true

private def vertices1017 : Vector code1017.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1017.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1017.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1017.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1017.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1017.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1017.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1017.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1017.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1017.extra 4))⟩]

private def edges1017 : List (code1017.Vertex × code1017.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1017.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1017.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1017.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1017.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1017.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1017.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1017.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1017.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1017.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1017.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1017.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1017.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1017.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1017.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1017.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1017.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1017.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1017.extra 4))⟩, Sum.inl 3)]

private theorem increasing1017 : MostafaCompact.increasing (vertices1017.toList.map (vertexKey code1017)) = true := Eq.refl true

private theorem verticesChecked1017 : (letI := codeOrder code1017; vertexVector code1017.Vertex) = vertices1017 :=
  vertexVector_of_increasing code1017 vertices1017 increasing1017

private theorem edgesChecked1017 : ((orderedEdges code1017) == edges1017) = true := Eq.refl true

private theorem adjRaw1017 : ((predecessorsFrom code1017 vertices1017 edges1017).toList == adj1017.toList) = true := Eq.refl true

private theorem adjChecked1017 : (letI := codeOrder code1017; indexedPredecessors code1017.graph) = adj1017 := by
  rw [← predecessorsFrom_eq, verticesChecked1017, beq_iff_eq.mp edgesChecked1017]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1017)

private theorem serial1017 : serialCode code1017 = [16, 289, 306, 560, 566] := Eq.refl [16, 289, 306, 560, 566]

private theorem decoded1017 : decodeKey 4 [16, 289, 306, 560, 566] = some code1017 := by
  rw [← serial1017]
  exact decodeKey_serial code1017 (by decide) (by decide +kernel)

private def code1018 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 1, 5].get⟩

private def adj1018 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [6, 7, 12], [1, 6], [4, 5], [2, 4], [2, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1018 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 2), (5, 2), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1018 : Vector Nat 13 := #v[0, 32, 46, 26, 42, 18, 22, 19, 25, 16, 11, 14, 23]

private theorem bfs1018 : bfsCheck 13 (adjData adj1018) (witnessData witness1018) = true := Eq.refl true

private theorem scores1018 : scoresCheck 13 2 (witnessData witness1018) scaled1018.toList = true := Eq.refl true

private theorem margin1018 : marginCheck 13 (adjData adj1018) scaled1018.toList = true := Eq.refl true

private def vertices1018 : Vector code1018.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1018.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1018.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1018.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1018.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1018.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1018.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1018.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1018.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1018.extra 4))⟩]

private def edges1018 : List (code1018.Vertex × code1018.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1018.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1018.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1018.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1018.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1018.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1018.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1018.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1018.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1018.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1018.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1018.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1018.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1018.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1018.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1018.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1018.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1018.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1018.extra 4))⟩, Sum.inl 3)]

private theorem increasing1018 : MostafaCompact.increasing (vertices1018.toList.map (vertexKey code1018)) = true := Eq.refl true

private theorem verticesChecked1018 : (letI := codeOrder code1018; vertexVector code1018.Vertex) = vertices1018 :=
  vertexVector_of_increasing code1018 vertices1018 increasing1018

private theorem edgesChecked1018 : ((orderedEdges code1018) == edges1018) = true := Eq.refl true

private theorem adjRaw1018 : ((predecessorsFrom code1018 vertices1018 edges1018).toList == adj1018.toList) = true := Eq.refl true

private theorem adjChecked1018 : (letI := codeOrder code1018; indexedPredecessors code1018.graph) = adj1018 := by
  rw [← predecessorsFrom_eq, verticesChecked1018, beq_iff_eq.mp edgesChecked1018]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1018)

private theorem serial1018 : serialCode code1018 = [16, 289, 306, 561, 565] := Eq.refl [16, 289, 306, 561, 565]

private theorem decoded1018 : decodeKey 4 [16, 289, 306, 561, 565] = some code1018 := by
  rw [← serial1018]
  exact decodeKey_serial code1018 (by decide) (by decide +kernel)

private def code1019 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 2, 4].get⟩

private def adj1019 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 8, 12], [1, 6], [4, 5], [2, 8], [4, 7], [2, 10], [9, 11], [10, 12], [4, 11]]

private def witness1019 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 3), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 3), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1019 : Vector Nat 13 := #v[0, 106, 128, 83, 116, 64, 71, 49, 46, 62, 43, 40, 56]

private theorem bfs1019 : bfsCheck 13 (adjData adj1019) (witnessData witness1019) = true := Eq.refl true

private theorem scores1019 : scoresCheck 13 6 (witnessData witness1019) scaled1019.toList = true := Eq.refl true

private theorem margin1019 : marginCheck 13 (adjData adj1019) scaled1019.toList = true := Eq.refl true

private def vertices1019 : Vector code1019.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1019.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1019.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1019.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1019.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1019.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1019.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1019.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1019.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1019.extra 4))⟩]

private def edges1019 : List (code1019.Vertex × code1019.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1019.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1019.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1019.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1019.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1019.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1019.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1019.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1019.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1019.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1019.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1019.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1019.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1019.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1019.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1019.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1019.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1019.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1019.extra 4))⟩, Sum.inl 3)]

private theorem increasing1019 : MostafaCompact.increasing (vertices1019.toList.map (vertexKey code1019)) = true := Eq.refl true

private theorem verticesChecked1019 : (letI := codeOrder code1019; vertexVector code1019.Vertex) = vertices1019 :=
  vertexVector_of_increasing code1019 vertices1019 increasing1019

private theorem edgesChecked1019 : ((orderedEdges code1019) == edges1019) = true := Eq.refl true

private theorem adjRaw1019 : ((predecessorsFrom code1019 vertices1019 edges1019).toList == adj1019.toList) = true := Eq.refl true

private theorem adjChecked1019 : (letI := codeOrder code1019; indexedPredecessors code1019.graph) = adj1019 := by
  rw [← predecessorsFrom_eq, verticesChecked1019, beq_iff_eq.mp edgesChecked1019]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1019)

private theorem serial1019 : serialCode code1019 = [16, 289, 306, 562, 564] := Eq.refl [16, 289, 306, 562, 564]

private theorem decoded1019 : decodeKey 4 [16, 289, 306, 562, 564] = some code1019 := by
  rw [← serial1019]
  exact decodeKey_serial code1019 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1008).take 12 = [[16, 288, 309, 562, 562], [16, 288, 310, 560, 563], [16, 288, 310, 561, 562], [16, 288, 311, 560, 562], [16, 288, 311, 561, 561], [16, 289, 305, 560, 567], [16, 289, 305, 561, 566], [16, 289, 305, 562, 565], [16, 289, 305, 563, 564], [16, 289, 306, 560, 566], [16, 289, 306, 561, 565], [16, 289, 306, 562, 564]] :=
  Eq.refl [[16, 288, 309, 562, 562], [16, 288, 310, 560, 563], [16, 288, 310, 561, 562], [16, 288, 311, 560, 562], [16, 288, 311, 561, 561], [16, 289, 305, 560, 567], [16, 289, 305, 561, 566], [16, 289, 305, 562, 565], [16, 289, 305, 563, 564], [16, 289, 306, 560, 566], [16, 289, 306, 561, 565], [16, 289, 306, 562, 564]]

theorem slice1008 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1008 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1008 (MostafaFinal.strict_of_compact code1008 adj1008 witness1008
    scaled1008 6 adjChecked1008.symm bfs1008 scores1008 margin1008)
  (scoresOn_cons decoded1009 (MostafaFinal.strict_of_compact code1009 adj1009 witness1009
    scaled1009 2 adjChecked1009.symm bfs1009 scores1009 margin1009)
  (scoresOn_cons decoded1010 (MostafaFinal.strict_of_compact code1010 adj1010 witness1010
    scaled1010 2 adjChecked1010.symm bfs1010 scores1010 margin1010)
  (scoresOn_cons decoded1011 (MostafaFinal.strict_of_compact code1011 adj1011 witness1011
    scaled1011 6 adjChecked1011.symm bfs1011 scores1011 margin1011)
  (scoresOn_cons decoded1012 (MostafaFinal.strict_of_compact code1012 adj1012 witness1012
    scaled1012 2 adjChecked1012.symm bfs1012 scores1012 margin1012)
  (scoresOn_cons decoded1013 (MostafaFinal.strict_of_compact code1013 adj1013 witness1013
    scaled1013 2 adjChecked1013.symm bfs1013 scores1013 margin1013)
  (scoresOn_cons decoded1014 (MostafaFinal.strict_of_compact code1014 adj1014 witness1014
    scaled1014 2 adjChecked1014.symm bfs1014 scores1014 margin1014)
  (scoresOn_cons decoded1015 (MostafaFinal.strict_of_compact code1015 adj1015 witness1015
    scaled1015 2 adjChecked1015.symm bfs1015 scores1015 margin1015)
  (scoresOn_cons decoded1016 (MostafaFinal.strict_of_compact code1016 adj1016 witness1016
    scaled1016 2 adjChecked1016.symm bfs1016 scores1016 margin1016)
  (scoresOn_cons decoded1017 (MostafaFinal.strict_of_compact code1017 adj1017 witness1017
    scaled1017 6 adjChecked1017.symm bfs1017 scores1017 margin1017)
  (scoresOn_cons decoded1018 (MostafaFinal.strict_of_compact code1018 adj1018 witness1018
    scaled1018 2 adjChecked1018.symm bfs1018 scores1018 margin1018)
  (scoresOn_cons decoded1019 (MostafaFinal.strict_of_compact code1019 adj1019 witness1019
    scaled1019 6 adjChecked1019.symm bfs1019 scores1019 margin1019)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1008N12
