/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1200N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1200 through 1211. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1200N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1200 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 1, 4].get⟩

private def adj1200 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 9, 13], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [3, 7], [2, 11], [10, 12], [11, 13], [3, 12]]

private def witness1200 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1200 : Vector Nat 14 := #v[0, 52, 60, 50, 26, 19, 17, 20, 30, 28, 22, 13, 11, 18]

private theorem bfs1200 : bfsCheck 14 (adjData adj1200) (witnessData witness1200) = true := Eq.refl true

private theorem scores1200 : scoresCheck 14 2 (witnessData witness1200) scaled1200.toList = true := Eq.refl true

private theorem margin1200 : marginCheck 14 (adjData adj1200) scaled1200.toList = true := Eq.refl true

private def vertices1200 : Vector code1200.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1200.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1200.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1200.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1200.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1200.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1200.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1200.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1200.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1200.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1200.extra 4))⟩]

private def edges1200 : List (code1200.Vertex × code1200.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1200.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1200.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1200.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1200.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1200.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1200.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1200.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1200.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1200.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1200.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1200.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1200.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1200.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1200.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1200.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1200.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1200.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1200.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1200.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1200.extra 4))⟩, Sum.inl 3)]

private theorem increasing1200 : MostafaCompact.increasing (vertices1200.toList.map (vertexKey code1200)) = true := Eq.refl true

private theorem verticesChecked1200 : (letI := codeOrder code1200; vertexVector code1200.Vertex) = vertices1200 :=
  vertexVector_of_increasing code1200 vertices1200 increasing1200

private theorem edgesChecked1200 : ((orderedEdges code1200) == edges1200) = true := Eq.refl true

private theorem adjRaw1200 : ((predecessorsFrom code1200 vertices1200 edges1200).toList == adj1200.toList) = true := Eq.refl true

private theorem adjChecked1200 : (letI := codeOrder code1200; indexedPredecessors code1200.graph) = adj1200 := by
  rw [← predecessorsFrom_eq, verticesChecked1200, beq_iff_eq.mp edgesChecked1200]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1200)

private theorem serial1200 : serialCode code1200 = [16, 288, 309, 561, 564] := Eq.refl [16, 288, 309, 561, 564]

private theorem decoded1200 : decodeKey 4 [16, 288, 309, 561, 564] = some code1200 := by
  rw [← serial1200]
  exact decodeKey_serial code1200 (by decide) (by decide +kernel)

private def code1201 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 2, 3].get⟩

private def adj1201 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 11], [9, 10, 13], [1, 5], [4, 6], [5, 7], [6, 10], [2, 9], [3, 8], [3, 7], [2, 12], [11, 13], [3, 12]]

private def witness1201 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (6, 2), (3, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (5, 2), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (1, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1201 : Vector Nat 14 := #v[0, 52, 53, 41, 29, 23, 21, 23, 23, 21, 28, 20, 16, 16]

private theorem bfs1201 : bfsCheck 14 (adjData adj1201) (witnessData witness1201) = true := Eq.refl true

private theorem scores1201 : scoresCheck 14 2 (witnessData witness1201) scaled1201.toList = true := Eq.refl true

private theorem margin1201 : marginCheck 14 (adjData adj1201) scaled1201.toList = true := Eq.refl true

private def vertices1201 : Vector code1201.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1201.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1201.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1201.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1201.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1201.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1201.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1201.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1201.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1201.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1201.extra 4))⟩]

private def edges1201 : List (code1201.Vertex × code1201.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1201.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1201.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1201.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1201.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1201.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1201.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1201.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1201.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1201.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1201.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1201.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1201.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1201.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1201.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1201.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1201.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1201.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1201.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1201.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1201.extra 4))⟩, Sum.inl 3)]

private theorem increasing1201 : MostafaCompact.increasing (vertices1201.toList.map (vertexKey code1201)) = true := Eq.refl true

private theorem verticesChecked1201 : (letI := codeOrder code1201; vertexVector code1201.Vertex) = vertices1201 :=
  vertexVector_of_increasing code1201 vertices1201 increasing1201

private theorem edgesChecked1201 : ((orderedEdges code1201) == edges1201) = true := Eq.refl true

private theorem adjRaw1201 : ((predecessorsFrom code1201 vertices1201 edges1201).toList == adj1201.toList) = true := Eq.refl true

private theorem adjChecked1201 : (letI := codeOrder code1201; indexedPredecessors code1201.graph) = adj1201 := by
  rw [← predecessorsFrom_eq, verticesChecked1201, beq_iff_eq.mp edgesChecked1201]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1201)

private theorem serial1201 : serialCode code1201 = [16, 288, 309, 562, 563] := Eq.refl [16, 288, 309, 562, 563]

private theorem decoded1201 : decodeKey 4 [16, 288, 309, 562, 563] = some code1201 := by
  rw [← serial1201]
  exact decodeKey_serial code1201 (by decide) (by decide +kernel)

private def code1202 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 0, 4].get⟩

private def adj1202 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 12, 13], [1, 5], [4, 6], [5, 7], [6, 8], [7, 13], [2, 10], [9, 11], [10, 12], [3, 11], [3, 8]]

private def witness1202 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled1202 : Vector Nat 14 := #v[0, 56, 67, 60, 30, 20, 14, 16, 24, 21, 8, 7, 19, 34]

private theorem bfs1202 : bfsCheck 14 (adjData adj1202) (witnessData witness1202) = true := Eq.refl true

private theorem scores1202 : scoresCheck 14 2 (witnessData witness1202) scaled1202.toList = true := Eq.refl true

private theorem margin1202 : marginCheck 14 (adjData adj1202) scaled1202.toList = true := Eq.refl true

private def vertices1202 : Vector code1202.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1202.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1202.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1202.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1202.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1202.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1202.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1202.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1202.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1202.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1202.extra 2))⟩]

private def edges1202 : List (code1202.Vertex × code1202.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1202.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1202.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1202.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1202.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1202.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1202.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1202.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1202.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1202.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1202.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1202.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1202.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1202.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1202.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1202.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1202.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1202.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1202.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1202.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1202.extra 4))⟩, Sum.inl 3)]

private theorem increasing1202 : MostafaCompact.increasing (vertices1202.toList.map (vertexKey code1202)) = true := Eq.refl true

private theorem verticesChecked1202 : (letI := codeOrder code1202; vertexVector code1202.Vertex) = vertices1202 :=
  vertexVector_of_increasing code1202 vertices1202 increasing1202

private theorem edgesChecked1202 : ((orderedEdges code1202) == edges1202) = true := Eq.refl true

private theorem adjRaw1202 : ((predecessorsFrom code1202 vertices1202 edges1202).toList == adj1202.toList) = true := Eq.refl true

private theorem adjChecked1202 : (letI := codeOrder code1202; indexedPredecessors code1202.graph) = adj1202 := by
  rw [← predecessorsFrom_eq, verticesChecked1202, beq_iff_eq.mp edgesChecked1202]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1202)

private theorem serial1202 : serialCode code1202 = [16, 288, 310, 560, 564] := Eq.refl [16, 288, 310, 560, 564]

private theorem decoded1202 : decodeKey 4 [16, 288, 310, 560, 564] = some code1202 := by
  rw [← serial1202]
  exact decodeKey_serial code1202 (by decide) (by decide +kernel)

private def code1203 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 1, 3].get⟩

private def adj1203 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 12, 13], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 13], [2, 11], [10, 12], [3, 11], [3, 9]]

private def witness1203 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 3), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (6, 3), (5, 1), (4, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 3), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (5, 2), (6, 3), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled1203 : Vector Nat 14 := #v[0, 165, 170, 143, 96, 74, 61, 62, 88, 75, 50, 31, 41, 96]

private theorem bfs1203 : bfsCheck 14 (adjData adj1203) (witnessData witness1203) = true := Eq.refl true

private theorem scores1203 : scoresCheck 14 6 (witnessData witness1203) scaled1203.toList = true := Eq.refl true

private theorem margin1203 : marginCheck 14 (adjData adj1203) scaled1203.toList = true := Eq.refl true

private def vertices1203 : Vector code1203.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1203.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1203.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1203.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1203.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1203.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1203.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1203.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1203.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1203.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1203.extra 2))⟩]

private def edges1203 : List (code1203.Vertex × code1203.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1203.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1203.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1203.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1203.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1203.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1203.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1203.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1203.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1203.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1203.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1203.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1203.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1203.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1203.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1203.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1203.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1203.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1203.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1203.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1203.extra 4))⟩, Sum.inl 3)]

private theorem increasing1203 : MostafaCompact.increasing (vertices1203.toList.map (vertexKey code1203)) = true := Eq.refl true

private theorem verticesChecked1203 : (letI := codeOrder code1203; vertexVector code1203.Vertex) = vertices1203 :=
  vertexVector_of_increasing code1203 vertices1203 increasing1203

private theorem edgesChecked1203 : ((orderedEdges code1203) == edges1203) = true := Eq.refl true

private theorem adjRaw1203 : ((predecessorsFrom code1203 vertices1203 edges1203).toList == adj1203.toList) = true := Eq.refl true

private theorem adjChecked1203 : (letI := codeOrder code1203; indexedPredecessors code1203.graph) = adj1203 := by
  rw [← predecessorsFrom_eq, verticesChecked1203, beq_iff_eq.mp edgesChecked1203]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1203)

private theorem serial1203 : serialCode code1203 = [16, 288, 310, 561, 563] := Eq.refl [16, 288, 310, 561, 563]

private theorem decoded1203 : decodeKey 4 [16, 288, 310, 561, 563] = some code1203 := by
  rw [← serial1203]
  exact decodeKey_serial code1203 (by decide) (by decide +kernel)

private def code1204 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 2, 2].get⟩

private def adj1204 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 11], [9, 12, 13], [1, 5], [4, 6], [5, 7], [6, 10], [2, 9], [3, 8], [7, 13], [2, 12], [3, 11], [3, 10]]

private def witness1204 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (6, 1), (3, 1), (4, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (5, 1), (2, 1), (3, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 1), (5, 2), (1, 1), (2, 1), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (5, 1), (2, 1), (5, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 2), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1204 : Vector Nat 14 := #v[0, 54, 50, 40, 34, 28, 24, 24, 19, 17, 26, 19, 17, 30]

private theorem bfs1204 : bfsCheck 14 (adjData adj1204) (witnessData witness1204) = true := Eq.refl true

private theorem scores1204 : scoresCheck 14 2 (witnessData witness1204) scaled1204.toList = true := Eq.refl true

private theorem margin1204 : marginCheck 14 (adjData adj1204) scaled1204.toList = true := Eq.refl true

private def vertices1204 : Vector code1204.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1204.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1204.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1204.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1204.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1204.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1204.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1204.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1204.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1204.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1204.extra 2))⟩]

private def edges1204 : List (code1204.Vertex × code1204.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1204.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1204.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1204.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1204.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1204.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1204.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1204.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1204.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1204.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1204.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1204.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1204.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1204.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1204.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1204.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1204.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1204.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1204.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1204.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1204.extra 4))⟩, Sum.inl 3)]

private theorem increasing1204 : MostafaCompact.increasing (vertices1204.toList.map (vertexKey code1204)) = true := Eq.refl true

private theorem verticesChecked1204 : (letI := codeOrder code1204; vertexVector code1204.Vertex) = vertices1204 :=
  vertexVector_of_increasing code1204 vertices1204 increasing1204

private theorem edgesChecked1204 : ((orderedEdges code1204) == edges1204) = true := Eq.refl true

private theorem adjRaw1204 : ((predecessorsFrom code1204 vertices1204 edges1204).toList == adj1204.toList) = true := Eq.refl true

private theorem adjChecked1204 : (letI := codeOrder code1204; indexedPredecessors code1204.graph) = adj1204 := by
  rw [← predecessorsFrom_eq, verticesChecked1204, beq_iff_eq.mp edgesChecked1204]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1204)

private theorem serial1204 : serialCode code1204 = [16, 288, 310, 562, 562] := Eq.refl [16, 288, 310, 562, 562]

private theorem decoded1204 : decodeKey 4 [16, 288, 310, 562, 562] = some code1204 := by
  rw [← serial1204]
  exact decodeKey_serial code1204 (by decide) (by decide +kernel)

private def code1205 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 7, 0, 3].get⟩

private def adj1205 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 11, 13], [1, 5], [4, 6], [5, 7], [6, 8], [7, 12], [2, 10], [9, 11], [3, 10], [8, 13], [3, 12]]

private def witness1205 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 2), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 2), (6, 1), (5, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1205 : Vector Nat 14 := #v[0, 58, 62, 56, 35, 27, 20, 18, 22, 12, 2, 10, 29, 37]

private theorem bfs1205 : bfsCheck 14 (adjData adj1205) (witnessData witness1205) = true := Eq.refl true

private theorem scores1205 : scoresCheck 14 2 (witnessData witness1205) scaled1205.toList = true := Eq.refl true

private theorem margin1205 : marginCheck 14 (adjData adj1205) scaled1205.toList = true := Eq.refl true

private def vertices1205 : Vector code1205.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1205.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1205.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1205.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1205.extra 2))⟩]

private def edges1205 : List (code1205.Vertex × code1205.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1205.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1205.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1205.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1205.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1205.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1205.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1205.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1205.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1205.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1205.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1205.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1205.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1205.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1205.extra 4))⟩, Sum.inl 3)]

private theorem increasing1205 : MostafaCompact.increasing (vertices1205.toList.map (vertexKey code1205)) = true := Eq.refl true

private theorem verticesChecked1205 : (letI := codeOrder code1205; vertexVector code1205.Vertex) = vertices1205 :=
  vertexVector_of_increasing code1205 vertices1205 increasing1205

private theorem edgesChecked1205 : ((orderedEdges code1205) == edges1205) = true := Eq.refl true

private theorem adjRaw1205 : ((predecessorsFrom code1205 vertices1205 edges1205).toList == adj1205.toList) = true := Eq.refl true

private theorem adjChecked1205 : (letI := codeOrder code1205; indexedPredecessors code1205.graph) = adj1205 := by
  rw [← predecessorsFrom_eq, verticesChecked1205, beq_iff_eq.mp edgesChecked1205]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1205)

private theorem serial1205 : serialCode code1205 = [16, 288, 311, 560, 563] := Eq.refl [16, 288, 311, 560, 563]

private theorem decoded1205 : decodeKey 4 [16, 288, 311, 560, 563] = some code1205 := by
  rw [← serial1205]
  exact decodeKey_serial code1205 (by decide) (by decide +kernel)

private def code1206 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 7, 1, 2].get⟩

private def adj1206 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 11, 13], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 12], [2, 11], [3, 10], [9, 13], [3, 12]]

private def witness1206 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 1), (3, 1), (4, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 1), (2, 1), (3, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (6, 2), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (6, 2), (5, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (4, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1206 : Vector Nat 14 := #v[0, 56, 50, 42, 36, 30, 25, 23, 26, 24, 11, 9, 28, 34]

private theorem bfs1206 : bfsCheck 14 (adjData adj1206) (witnessData witness1206) = true := Eq.refl true

private theorem scores1206 : scoresCheck 14 2 (witnessData witness1206) scaled1206.toList = true := Eq.refl true

private theorem margin1206 : marginCheck 14 (adjData adj1206) scaled1206.toList = true := Eq.refl true

private def vertices1206 : Vector code1206.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1206.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1206.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1206.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1206.extra 2))⟩]

private def edges1206 : List (code1206.Vertex × code1206.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1206.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1206.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1206.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1206.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1206.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1206.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1206.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1206.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1206.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1206.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1206.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1206.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1206.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1206.extra 4))⟩, Sum.inl 3)]

private theorem increasing1206 : MostafaCompact.increasing (vertices1206.toList.map (vertexKey code1206)) = true := Eq.refl true

private theorem verticesChecked1206 : (letI := codeOrder code1206; vertexVector code1206.Vertex) = vertices1206 :=
  vertexVector_of_increasing code1206 vertices1206 increasing1206

private theorem edgesChecked1206 : ((orderedEdges code1206) == edges1206) = true := Eq.refl true

private theorem adjRaw1206 : ((predecessorsFrom code1206 vertices1206 edges1206).toList == adj1206.toList) = true := Eq.refl true

private theorem adjChecked1206 : (letI := codeOrder code1206; indexedPredecessors code1206.graph) = adj1206 := by
  rw [← predecessorsFrom_eq, verticesChecked1206, beq_iff_eq.mp edgesChecked1206]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1206)

private theorem serial1206 : serialCode code1206 = [16, 288, 311, 561, 562] := Eq.refl [16, 288, 311, 561, 562]

private theorem decoded1206 : decodeKey 4 [16, 288, 311, 561, 562] = some code1206 := by
  rw [← serial1206]
  exact decodeKey_serial code1206 (by decide) (by decide +kernel)

private def code1207 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 8, 0, 2].get⟩

private def adj1207 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 10, 13], [1, 5], [4, 6], [5, 7], [6, 8], [7, 11], [2, 10], [3, 9], [8, 12], [11, 13], [3, 12]]

private def witness1207 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (3, 1), (4, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 2), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 2), (5, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (0, 1), (1, 1), (5, 2), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1207 : Vector Nat 14 := #v[0, 58, 55, 50, 38, 32, 26, 22, 22, 6, 5, 26, 32, 38]

private theorem bfs1207 : bfsCheck 14 (adjData adj1207) (witnessData witness1207) = true := Eq.refl true

private theorem scores1207 : scoresCheck 14 2 (witnessData witness1207) scaled1207.toList = true := Eq.refl true

private theorem margin1207 : marginCheck 14 (adjData adj1207) scaled1207.toList = true := Eq.refl true

private def vertices1207 : Vector code1207.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1207.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1207.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1207.extra 2))⟩]

private def edges1207 : List (code1207.Vertex × code1207.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1207.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1207.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1207.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1207.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1207.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1207.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1207.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1207.extra 2))⟩), (Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1207.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1207.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1207.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1207.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1207.extra 4))⟩, Sum.inl 3)]

private theorem increasing1207 : MostafaCompact.increasing (vertices1207.toList.map (vertexKey code1207)) = true := Eq.refl true

private theorem verticesChecked1207 : (letI := codeOrder code1207; vertexVector code1207.Vertex) = vertices1207 :=
  vertexVector_of_increasing code1207 vertices1207 increasing1207

private theorem edgesChecked1207 : ((orderedEdges code1207) == edges1207) = true := Eq.refl true

private theorem adjRaw1207 : ((predecessorsFrom code1207 vertices1207 edges1207).toList == adj1207.toList) = true := Eq.refl true

private theorem adjChecked1207 : (letI := codeOrder code1207; indexedPredecessors code1207.graph) = adj1207 := by
  rw [← predecessorsFrom_eq, verticesChecked1207, beq_iff_eq.mp edgesChecked1207]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1207)

private theorem serial1207 : serialCode code1207 = [16, 288, 312, 560, 562] := Eq.refl [16, 288, 312, 560, 562]

private theorem decoded1207 : decodeKey 4 [16, 288, 312, 560, 562] = some code1207 := by
  rw [← serial1207]
  exact decodeKey_serial code1207 (by decide) (by decide +kernel)

private def code1208 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 8, 1, 1].get⟩

private def adj1208 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 10, 13], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 11], [2, 3], [9, 12], [11, 13], [3, 12]]

private def witness1208 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 1), (3, 1), (7, 3), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 1), (2, 1), (6, 3), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (6, 3), (1, 1), (5, 2), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (4, 2), (5, 2), (6, 3), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 3), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(4, 1), (3, 1), (4, 1), (6, 3), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 2), (1, 1), (6, 2), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (0, 1), (5, 1), (2, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 3), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (2, 2), (5, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 3), (6, 3), (5, 2), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (6, 3), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (5, 2), (6, 3), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1208 : Vector Nat 14 := #v[0, 170, 143, 125, 116, 102, 88, 78, 51, 76, 51, 82, 94, 108]

private theorem bfs1208 : bfsCheck 14 (adjData adj1208) (witnessData witness1208) = true := Eq.refl true

private theorem scores1208 : scoresCheck 14 6 (witnessData witness1208) scaled1208.toList = true := Eq.refl true

private theorem margin1208 : marginCheck 14 (adjData adj1208) scaled1208.toList = true := Eq.refl true

private def vertices1208 : Vector code1208.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1208.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1208.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1208.extra 2))⟩]

private def edges1208 : List (code1208.Vertex × code1208.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1208.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1208.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1208.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1208.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1208.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1208.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1208.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1208.extra 2))⟩), (Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1208.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1208.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1208.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1208.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1208.extra 4))⟩, Sum.inl 3)]

private theorem increasing1208 : MostafaCompact.increasing (vertices1208.toList.map (vertexKey code1208)) = true := Eq.refl true

private theorem verticesChecked1208 : (letI := codeOrder code1208; vertexVector code1208.Vertex) = vertices1208 :=
  vertexVector_of_increasing code1208 vertices1208 increasing1208

private theorem edgesChecked1208 : ((orderedEdges code1208) == edges1208) = true := Eq.refl true

private theorem adjRaw1208 : ((predecessorsFrom code1208 vertices1208 edges1208).toList == adj1208.toList) = true := Eq.refl true

private theorem adjChecked1208 : (letI := codeOrder code1208; indexedPredecessors code1208.graph) = adj1208 := by
  rw [← predecessorsFrom_eq, verticesChecked1208, beq_iff_eq.mp edgesChecked1208]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1208)

private theorem serial1208 : serialCode code1208 = [16, 288, 312, 561, 561] := Eq.refl [16, 288, 312, 561, 561]

private theorem decoded1208 : decodeKey 4 [16, 288, 312, 561, 561] = some code1208 := by
  rw [← serial1208]
  exact decodeKey_serial code1208 (by decide) (by decide +kernel)

private def code1209 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 0, 8].get⟩

private def adj1209 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 5, 13], [1, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1209 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 2), (6, 2), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1209 : Vector Nat 14 := #v[0, 26, 57, 20, 57, 20, 40, 32, 24, 17, 17, 24, 32, 40]

private theorem bfs1209 : bfsCheck 14 (adjData adj1209) (witnessData witness1209) = true := Eq.refl true

private theorem scores1209 : scoresCheck 14 2 (witnessData witness1209) scaled1209.toList = true := Eq.refl true

private theorem margin1209 : marginCheck 14 (adjData adj1209) scaled1209.toList = true := Eq.refl true

private def vertices1209 : Vector code1209.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1209.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1209.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1209.extra 4))⟩]

private def edges1209 : List (code1209.Vertex × code1209.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1209.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1209.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1209.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1209.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1209.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1209.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1209.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1209.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1209.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1209.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1209.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1209.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1209.extra 4))⟩, Sum.inl 3)]

private theorem increasing1209 : MostafaCompact.increasing (vertices1209.toList.map (vertexKey code1209)) = true := Eq.refl true

private theorem verticesChecked1209 : (letI := codeOrder code1209; vertexVector code1209.Vertex) = vertices1209 :=
  vertexVector_of_increasing code1209 vertices1209 increasing1209

private theorem edgesChecked1209 : ((orderedEdges code1209) == edges1209) = true := Eq.refl true

private theorem adjRaw1209 : ((predecessorsFrom code1209 vertices1209 edges1209).toList == adj1209.toList) = true := Eq.refl true

private theorem adjChecked1209 : (letI := codeOrder code1209; indexedPredecessors code1209.graph) = adj1209 := by
  rw [← predecessorsFrom_eq, verticesChecked1209, beq_iff_eq.mp edgesChecked1209]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1209)

private theorem serial1209 : serialCode code1209 = [16, 289, 305, 560, 568] := Eq.refl [16, 289, 305, 560, 568]

private theorem decoded1209 : decodeKey 4 [16, 289, 305, 560, 568] = some code1209 := by
  rw [← serial1209]
  exact decodeKey_serial code1209 (by decide) (by decide +kernel)

private def code1210 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 1, 7].get⟩

private def adj1210 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [5, 6, 13], [1, 4], [2, 4], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1210 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 2), (6, 3), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (4, 1), (5, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (5, 2), (6, 3), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1210 : Vector Nat 14 := #v[0, 100, 155, 71, 155, 71, 70, 108, 84, 62, 52, 62, 84, 108]

private theorem bfs1210 : bfsCheck 14 (adjData adj1210) (witnessData witness1210) = true := Eq.refl true

private theorem scores1210 : scoresCheck 14 6 (witnessData witness1210) scaled1210.toList = true := Eq.refl true

private theorem margin1210 : marginCheck 14 (adjData adj1210) scaled1210.toList = true := Eq.refl true

private def vertices1210 : Vector code1210.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1210.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1210.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1210.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1210.extra 4))⟩]

private def edges1210 : List (code1210.Vertex × code1210.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1210.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1210.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1210.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1210.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1210.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1210.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1210.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1210.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1210.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1210.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1210.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1210.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1210.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1210.extra 4))⟩, Sum.inl 3)]

private theorem increasing1210 : MostafaCompact.increasing (vertices1210.toList.map (vertexKey code1210)) = true := Eq.refl true

private theorem verticesChecked1210 : (letI := codeOrder code1210; vertexVector code1210.Vertex) = vertices1210 :=
  vertexVector_of_increasing code1210 vertices1210 increasing1210

private theorem edgesChecked1210 : ((orderedEdges code1210) == edges1210) = true := Eq.refl true

private theorem adjRaw1210 : ((predecessorsFrom code1210 vertices1210 edges1210).toList == adj1210.toList) = true := Eq.refl true

private theorem adjChecked1210 : (letI := codeOrder code1210; indexedPredecessors code1210.graph) = adj1210 := by
  rw [← predecessorsFrom_eq, verticesChecked1210, beq_iff_eq.mp edgesChecked1210]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1210)

private theorem serial1210 : serialCode code1210 = [16, 289, 305, 561, 567] := Eq.refl [16, 289, 305, 561, 567]

private theorem decoded1210 : decodeKey 4 [16, 289, 305, 561, 567] = some code1210 := by
  rw [← serial1210]
  exact decodeKey_serial code1210 (by decide) (by decide +kernel)

private def code1211 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 2, 6].get⟩

private def adj1211 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 7, 13], [1, 4], [2, 7], [4, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1211 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 2), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1211 : Vector Nat 14 := #v[0, 38, 48, 26, 48, 26, 18, 18, 32, 24, 18, 18, 24, 32]

private theorem bfs1211 : bfsCheck 14 (adjData adj1211) (witnessData witness1211) = true := Eq.refl true

private theorem scores1211 : scoresCheck 14 2 (witnessData witness1211) scaled1211.toList = true := Eq.refl true

private theorem margin1211 : marginCheck 14 (adjData adj1211) scaled1211.toList = true := Eq.refl true

private def vertices1211 : Vector code1211.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1211.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1211.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1211.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1211.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1211.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1211.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1211.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1211.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1211.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1211.extra 4))⟩]

private def edges1211 : List (code1211.Vertex × code1211.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1211.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1211.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1211.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1211.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1211.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1211.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1211.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1211.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1211.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1211.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1211.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1211.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1211.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1211.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1211.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1211.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1211.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1211.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1211.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1211.extra 4))⟩, Sum.inl 3)]

private theorem increasing1211 : MostafaCompact.increasing (vertices1211.toList.map (vertexKey code1211)) = true := Eq.refl true

private theorem verticesChecked1211 : (letI := codeOrder code1211; vertexVector code1211.Vertex) = vertices1211 :=
  vertexVector_of_increasing code1211 vertices1211 increasing1211

private theorem edgesChecked1211 : ((orderedEdges code1211) == edges1211) = true := Eq.refl true

private theorem adjRaw1211 : ((predecessorsFrom code1211 vertices1211 edges1211).toList == adj1211.toList) = true := Eq.refl true

private theorem adjChecked1211 : (letI := codeOrder code1211; indexedPredecessors code1211.graph) = adj1211 := by
  rw [← predecessorsFrom_eq, verticesChecked1211, beq_iff_eq.mp edgesChecked1211]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1211)

private theorem serial1211 : serialCode code1211 = [16, 289, 305, 562, 566] := Eq.refl [16, 289, 305, 562, 566]

private theorem decoded1211 : decodeKey 4 [16, 289, 305, 562, 566] = some code1211 := by
  rw [← serial1211]
  exact decodeKey_serial code1211 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1200).take 12 = [[16, 288, 309, 561, 564], [16, 288, 309, 562, 563], [16, 288, 310, 560, 564], [16, 288, 310, 561, 563], [16, 288, 310, 562, 562], [16, 288, 311, 560, 563], [16, 288, 311, 561, 562], [16, 288, 312, 560, 562], [16, 288, 312, 561, 561], [16, 289, 305, 560, 568], [16, 289, 305, 561, 567], [16, 289, 305, 562, 566]] :=
  Eq.refl [[16, 288, 309, 561, 564], [16, 288, 309, 562, 563], [16, 288, 310, 560, 564], [16, 288, 310, 561, 563], [16, 288, 310, 562, 562], [16, 288, 311, 560, 563], [16, 288, 311, 561, 562], [16, 288, 312, 560, 562], [16, 288, 312, 561, 561], [16, 289, 305, 560, 568], [16, 289, 305, 561, 567], [16, 289, 305, 562, 566]]

theorem slice1200 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1200 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1200 (MostafaFinal.strict_of_compact code1200 adj1200 witness1200
    scaled1200 2 adjChecked1200.symm bfs1200 scores1200 margin1200)
  (scoresOn_cons decoded1201 (MostafaFinal.strict_of_compact code1201 adj1201 witness1201
    scaled1201 2 adjChecked1201.symm bfs1201 scores1201 margin1201)
  (scoresOn_cons decoded1202 (MostafaFinal.strict_of_compact code1202 adj1202 witness1202
    scaled1202 2 adjChecked1202.symm bfs1202 scores1202 margin1202)
  (scoresOn_cons decoded1203 (MostafaFinal.strict_of_compact code1203 adj1203 witness1203
    scaled1203 6 adjChecked1203.symm bfs1203 scores1203 margin1203)
  (scoresOn_cons decoded1204 (MostafaFinal.strict_of_compact code1204 adj1204 witness1204
    scaled1204 2 adjChecked1204.symm bfs1204 scores1204 margin1204)
  (scoresOn_cons decoded1205 (MostafaFinal.strict_of_compact code1205 adj1205 witness1205
    scaled1205 2 adjChecked1205.symm bfs1205 scores1205 margin1205)
  (scoresOn_cons decoded1206 (MostafaFinal.strict_of_compact code1206 adj1206 witness1206
    scaled1206 2 adjChecked1206.symm bfs1206 scores1206 margin1206)
  (scoresOn_cons decoded1207 (MostafaFinal.strict_of_compact code1207 adj1207 witness1207
    scaled1207 2 adjChecked1207.symm bfs1207 scores1207 margin1207)
  (scoresOn_cons decoded1208 (MostafaFinal.strict_of_compact code1208 adj1208 witness1208
    scaled1208 6 adjChecked1208.symm bfs1208 scores1208 margin1208)
  (scoresOn_cons decoded1209 (MostafaFinal.strict_of_compact code1209 adj1209 witness1209
    scaled1209 2 adjChecked1209.symm bfs1209 scores1209 margin1209)
  (scoresOn_cons decoded1210 (MostafaFinal.strict_of_compact code1210 adj1210 witness1210
    scaled1210 6 adjChecked1210.symm bfs1210 scores1210 margin1210)
  (scoresOn_cons decoded1211 (MostafaFinal.strict_of_compact code1211 adj1211 witness1211
    scaled1211 2 adjChecked1211.symm bfs1211 scores1211 margin1211)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1200N12
