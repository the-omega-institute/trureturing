/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1056N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1056 through 1067. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1056N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1056 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 2, 4].get⟩

private def adj1056 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 8, 12], [2, 6], [4, 5], [3, 8], [4, 7], [3, 10], [9, 11], [10, 12], [4, 11]]

private def witness1056 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1056 : Vector Nat 13 := #v[0, 22, 52, 47, 31, 22, 20, 15, 11, 23, 15, 11, 15]

private theorem bfs1056 : bfsCheck 13 (adjData adj1056) (witnessData witness1056) = true := Eq.refl true

private theorem scores1056 : scoresCheck 13 2 (witnessData witness1056) scaled1056.toList = true := Eq.refl true

private theorem margin1056 : marginCheck 13 (adjData adj1056) scaled1056.toList = true := Eq.refl true

private def vertices1056 : Vector code1056.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1056.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1056.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1056.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1056.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1056.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1056.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1056.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1056.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1056.extra 4))⟩]

private def edges1056 : List (code1056.Vertex × code1056.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1056.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1056.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1056.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1056.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1056.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1056.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1056.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1056.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1056.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1056.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1056.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1056.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1056.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1056.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1056.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1056.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1056.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1056.extra 4))⟩, Sum.inl 3)]

private theorem increasing1056 : MostafaCompact.increasing (vertices1056.toList.map (vertexKey code1056)) = true := Eq.refl true

private theorem verticesChecked1056 : (letI := codeOrder code1056; vertexVector code1056.Vertex) = vertices1056 :=
  vertexVector_of_increasing code1056 vertices1056 increasing1056

private theorem edgesChecked1056 : ((orderedEdges code1056) == edges1056) = true := Eq.refl true

private theorem adjRaw1056 : ((predecessorsFrom code1056 vertices1056 edges1056).toList == adj1056.toList) = true := Eq.refl true

private theorem adjChecked1056 : (letI := codeOrder code1056; indexedPredecessors code1056.graph) = adj1056 := by
  rw [← predecessorsFrom_eq, verticesChecked1056, beq_iff_eq.mp edgesChecked1056]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1056)

private theorem serial1056 : serialCode code1056 = [17, 288, 306, 562, 564] := Eq.refl [17, 288, 306, 562, 564]

private theorem decoded1056 : decodeKey 4 [17, 288, 306, 562, 564] = some code1056 := by
  rw [← serial1056]
  exact decodeKey_serial code1056 (by decide) (by decide +kernel)

private def code1057 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 3, 3].get⟩

private def adj1057 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 10], [6, 9, 12], [2, 6], [4, 5], [3, 8], [7, 9], [4, 8], [3, 11], [10, 12], [4, 11]]

private def witness1057 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 3), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 3), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1057 : Vector Nat 13 := #v[0, 66, 158, 141, 93, 68, 62, 56, 38, 38, 56, 38, 38]

private theorem bfs1057 : bfsCheck 13 (adjData adj1057) (witnessData witness1057) = true := Eq.refl true

private theorem scores1057 : scoresCheck 13 6 (witnessData witness1057) scaled1057.toList = true := Eq.refl true

private theorem margin1057 : marginCheck 13 (adjData adj1057) scaled1057.toList = true := Eq.refl true

private def vertices1057 : Vector code1057.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1057.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1057.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1057.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1057.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1057.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1057.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1057.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1057.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1057.extra 4))⟩]

private def edges1057 : List (code1057.Vertex × code1057.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1057.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1057.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1057.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1057.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1057.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1057.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1057.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1057.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1057.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1057.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1057.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1057.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1057.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1057.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1057.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1057.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1057.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1057.extra 4))⟩, Sum.inl 3)]

private theorem increasing1057 : MostafaCompact.increasing (vertices1057.toList.map (vertexKey code1057)) = true := Eq.refl true

private theorem verticesChecked1057 : (letI := codeOrder code1057; vertexVector code1057.Vertex) = vertices1057 :=
  vertexVector_of_increasing code1057 vertices1057 increasing1057

private theorem edgesChecked1057 : ((orderedEdges code1057) == edges1057) = true := Eq.refl true

private theorem adjRaw1057 : ((predecessorsFrom code1057 vertices1057 edges1057).toList == adj1057.toList) = true := Eq.refl true

private theorem adjChecked1057 : (letI := codeOrder code1057; indexedPredecessors code1057.graph) = adj1057 := by
  rw [← predecessorsFrom_eq, verticesChecked1057, beq_iff_eq.mp edgesChecked1057]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1057)

private theorem serial1057 : serialCode code1057 = [17, 288, 306, 563, 563] := Eq.refl [17, 288, 306, 563, 563]

private theorem decoded1057 : decodeKey 4 [17, 288, 306, 563, 563] = some code1057 := by
  rw [← serial1057]
  exact decodeKey_serial code1057 (by decide) (by decide +kernel)

private def code1058 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 0, 5].get⟩

private def adj1058 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 7, 12], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1058 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1058 : Vector Nat 13 := #v[0, 22, 54, 62, 46, 12, 8, 14, 26, 14, 6, 10, 22]

private theorem bfs1058 : bfsCheck 13 (adjData adj1058) (witnessData witness1058) = true := Eq.refl true

private theorem scores1058 : scoresCheck 13 2 (witnessData witness1058) scaled1058.toList = true := Eq.refl true

private theorem margin1058 : marginCheck 13 (adjData adj1058) scaled1058.toList = true := Eq.refl true

private def vertices1058 : Vector code1058.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1058.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1058.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1058.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1058.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1058.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1058.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1058.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1058.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1058.extra 4))⟩]

private def edges1058 : List (code1058.Vertex × code1058.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1058.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1058.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1058.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1058.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1058.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1058.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1058.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1058.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1058.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1058.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1058.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1058.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1058.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1058.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1058.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1058.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1058.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1058.extra 4))⟩, Sum.inl 3)]

private theorem increasing1058 : MostafaCompact.increasing (vertices1058.toList.map (vertexKey code1058)) = true := Eq.refl true

private theorem verticesChecked1058 : (letI := codeOrder code1058; vertexVector code1058.Vertex) = vertices1058 :=
  vertexVector_of_increasing code1058 vertices1058 increasing1058

private theorem edgesChecked1058 : ((orderedEdges code1058) == edges1058) = true := Eq.refl true

private theorem adjRaw1058 : ((predecessorsFrom code1058 vertices1058 edges1058).toList == adj1058.toList) = true := Eq.refl true

private theorem adjChecked1058 : (letI := codeOrder code1058; indexedPredecessors code1058.graph) = adj1058 := by
  rw [← predecessorsFrom_eq, verticesChecked1058, beq_iff_eq.mp edgesChecked1058]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1058)

private theorem serial1058 : serialCode code1058 = [17, 288, 307, 560, 565] := Eq.refl [17, 288, 307, 560, 565]

private theorem decoded1058 : decodeKey 4 [17, 288, 307, 560, 565] = some code1058 := by
  rw [← serial1058]
  exact decodeKey_serial code1058 (by decide) (by decide +kernel)

private def code1059 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 1, 4].get⟩

private def adj1059 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [7, 8, 12], [2, 6], [5, 7], [4, 6], [3, 4], [3, 10], [9, 11], [10, 12], [4, 11]]

private def witness1059 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1059 : Vector Nat 13 := #v[0, 22, 54, 54, 34, 17, 13, 14, 22, 22, 13, 9, 14]

private theorem bfs1059 : bfsCheck 13 (adjData adj1059) (witnessData witness1059) = true := Eq.refl true

private theorem scores1059 : scoresCheck 13 2 (witnessData witness1059) scaled1059.toList = true := Eq.refl true

private theorem margin1059 : marginCheck 13 (adjData adj1059) scaled1059.toList = true := Eq.refl true

private def vertices1059 : Vector code1059.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1059.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1059.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1059.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1059.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1059.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1059.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1059.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1059.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1059.extra 4))⟩]

private def edges1059 : List (code1059.Vertex × code1059.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1059.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1059.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1059.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1059.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1059.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1059.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1059.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1059.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1059.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1059.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1059.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1059.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1059.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1059.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1059.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1059.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1059.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1059.extra 4))⟩, Sum.inl 3)]

private theorem increasing1059 : MostafaCompact.increasing (vertices1059.toList.map (vertexKey code1059)) = true := Eq.refl true

private theorem verticesChecked1059 : (letI := codeOrder code1059; vertexVector code1059.Vertex) = vertices1059 :=
  vertexVector_of_increasing code1059 vertices1059 increasing1059

private theorem edgesChecked1059 : ((orderedEdges code1059) == edges1059) = true := Eq.refl true

private theorem adjRaw1059 : ((predecessorsFrom code1059 vertices1059 edges1059).toList == adj1059.toList) = true := Eq.refl true

private theorem adjChecked1059 : (letI := codeOrder code1059; indexedPredecessors code1059.graph) = adj1059 := by
  rw [← predecessorsFrom_eq, verticesChecked1059, beq_iff_eq.mp edgesChecked1059]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1059)

private theorem serial1059 : serialCode code1059 = [17, 288, 307, 561, 564] := Eq.refl [17, 288, 307, 561, 564]

private theorem decoded1059 : decodeKey 4 [17, 288, 307, 561, 564] = some code1059 := by
  rw [← serial1059]
  exact decodeKey_serial code1059 (by decide) (by decide +kernel)

private def code1060 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 2, 3].get⟩

private def adj1060 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 10], [7, 9, 12], [2, 6], [5, 7], [4, 6], [3, 9], [4, 8], [3, 11], [10, 12], [4, 11]]

private def witness1060 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1060 : Vector Nat 13 := #v[0, 22, 55, 49, 27, 21, 17, 17, 17, 13, 20, 14, 12]

private theorem bfs1060 : bfsCheck 13 (adjData adj1060) (witnessData witness1060) = true := Eq.refl true

private theorem scores1060 : scoresCheck 13 2 (witnessData witness1060) scaled1060.toList = true := Eq.refl true

private theorem margin1060 : marginCheck 13 (adjData adj1060) scaled1060.toList = true := Eq.refl true

private def vertices1060 : Vector code1060.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1060.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1060.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1060.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1060.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1060.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1060.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1060.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1060.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1060.extra 4))⟩]

private def edges1060 : List (code1060.Vertex × code1060.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1060.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1060.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1060.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1060.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1060.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1060.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1060.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1060.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1060.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1060.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1060.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1060.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1060.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1060.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1060.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1060.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1060.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1060.extra 4))⟩, Sum.inl 3)]

private theorem increasing1060 : MostafaCompact.increasing (vertices1060.toList.map (vertexKey code1060)) = true := Eq.refl true

private theorem verticesChecked1060 : (letI := codeOrder code1060; vertexVector code1060.Vertex) = vertices1060 :=
  vertexVector_of_increasing code1060 vertices1060 increasing1060

private theorem edgesChecked1060 : ((orderedEdges code1060) == edges1060) = true := Eq.refl true

private theorem adjRaw1060 : ((predecessorsFrom code1060 vertices1060 edges1060).toList == adj1060.toList) = true := Eq.refl true

private theorem adjChecked1060 : (letI := codeOrder code1060; indexedPredecessors code1060.graph) = adj1060 := by
  rw [← predecessorsFrom_eq, verticesChecked1060, beq_iff_eq.mp edgesChecked1060]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1060)

private theorem serial1060 : serialCode code1060 = [17, 288, 307, 562, 563] := Eq.refl [17, 288, 307, 562, 563]

private theorem decoded1060 : decodeKey 4 [17, 288, 307, 562, 563] = some code1060 := by
  rw [← serial1060]
  exact decodeKey_serial code1060 (by decide) (by decide +kernel)

private def code1061 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 0, 4].get⟩

private def adj1061 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 8, 12], [2, 6], [5, 7], [6, 8], [4, 7], [3, 10], [9, 11], [10, 12], [4, 11]]

private def witness1061 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1061 : Vector Nat 13 := #v[0, 22, 58, 60, 46, 18, 10, 10, 18, 20, 8, 6, 16]

private theorem bfs1061 : bfsCheck 13 (adjData adj1061) (witnessData witness1061) = true := Eq.refl true

private theorem scores1061 : scoresCheck 13 2 (witnessData witness1061) scaled1061.toList = true := Eq.refl true

private theorem margin1061 : marginCheck 13 (adjData adj1061) scaled1061.toList = true := Eq.refl true

private def vertices1061 : Vector code1061.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1061.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1061.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1061.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1061.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1061.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1061.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1061.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1061.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1061.extra 4))⟩]

private def edges1061 : List (code1061.Vertex × code1061.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1061.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1061.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1061.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1061.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1061.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1061.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1061.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1061.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1061.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1061.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1061.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1061.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1061.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1061.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1061.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1061.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1061.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1061.extra 4))⟩, Sum.inl 3)]

private theorem increasing1061 : MostafaCompact.increasing (vertices1061.toList.map (vertexKey code1061)) = true := Eq.refl true

private theorem verticesChecked1061 : (letI := codeOrder code1061; vertexVector code1061.Vertex) = vertices1061 :=
  vertexVector_of_increasing code1061 vertices1061 increasing1061

private theorem edgesChecked1061 : ((orderedEdges code1061) == edges1061) = true := Eq.refl true

private theorem adjRaw1061 : ((predecessorsFrom code1061 vertices1061 edges1061).toList == adj1061.toList) = true := Eq.refl true

private theorem adjChecked1061 : (letI := codeOrder code1061; indexedPredecessors code1061.graph) = adj1061 := by
  rw [← predecessorsFrom_eq, verticesChecked1061, beq_iff_eq.mp edgesChecked1061]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1061)

private theorem serial1061 : serialCode code1061 = [17, 288, 308, 560, 564] := Eq.refl [17, 288, 308, 560, 564]

private theorem decoded1061 : decodeKey 4 [17, 288, 308, 560, 564] = some code1061 := by
  rw [← serial1061]
  exact decodeKey_serial code1061 (by decide) (by decide +kernel)

private def code1062 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 1, 3].get⟩

private def adj1062 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 10], [8, 9, 12], [2, 6], [5, 7], [6, 8], [4, 7], [3, 4], [3, 11], [10, 12], [4, 11]]

private def witness1062 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1062 : Vector Nat 13 := #v[0, 66, 174, 155, 101, 68, 49, 44, 54, 67, 50, 28, 32]

private theorem bfs1062 : bfsCheck 13 (adjData adj1062) (witnessData witness1062) = true := Eq.refl true

private theorem scores1062 : scoresCheck 13 6 (witnessData witness1062) scaled1062.toList = true := Eq.refl true

private theorem margin1062 : marginCheck 13 (adjData adj1062) scaled1062.toList = true := Eq.refl true

private def vertices1062 : Vector code1062.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1062.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1062.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1062.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1062.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1062.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1062.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1062.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1062.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1062.extra 4))⟩]

private def edges1062 : List (code1062.Vertex × code1062.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1062.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1062.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1062.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1062.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1062.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1062.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1062.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1062.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1062.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1062.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1062.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1062.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1062.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1062.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1062.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1062.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1062.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1062.extra 4))⟩, Sum.inl 3)]

private theorem increasing1062 : MostafaCompact.increasing (vertices1062.toList.map (vertexKey code1062)) = true := Eq.refl true

private theorem verticesChecked1062 : (letI := codeOrder code1062; vertexVector code1062.Vertex) = vertices1062 :=
  vertexVector_of_increasing code1062 vertices1062 increasing1062

private theorem edgesChecked1062 : ((orderedEdges code1062) == edges1062) = true := Eq.refl true

private theorem adjRaw1062 : ((predecessorsFrom code1062 vertices1062 edges1062).toList == adj1062.toList) = true := Eq.refl true

private theorem adjChecked1062 : (letI := codeOrder code1062; indexedPredecessors code1062.graph) = adj1062 := by
  rw [← predecessorsFrom_eq, verticesChecked1062, beq_iff_eq.mp edgesChecked1062]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1062)

private theorem serial1062 : serialCode code1062 = [17, 288, 308, 561, 563] := Eq.refl [17, 288, 308, 561, 563]

private theorem decoded1062 : decodeKey 4 [17, 288, 308, 561, 563] = some code1062 := by
  rw [← serial1062]
  exact decodeKey_serial code1062 (by decide) (by decide +kernel)

private def code1063 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 4, 2, 2].get⟩

private def adj1063 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [8, 10, 12], [2, 6], [5, 7], [6, 8], [4, 7], [3, 10], [4, 9], [3, 12], [4, 11]]

private def witness1063 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1063 : Vector Nat 13 := #v[0, 22, 58, 46, 26, 26, 20, 18, 18, 16, 12, 16, 12]

private theorem bfs1063 : bfsCheck 13 (adjData adj1063) (witnessData witness1063) = true := Eq.refl true

private theorem scores1063 : scoresCheck 13 2 (witnessData witness1063) scaled1063.toList = true := Eq.refl true

private theorem margin1063 : marginCheck 13 (adjData adj1063) scaled1063.toList = true := Eq.refl true

private def vertices1063 : Vector code1063.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1063.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1063.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1063.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1063.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1063.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1063.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1063.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1063.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1063.extra 4))⟩]

private def edges1063 : List (code1063.Vertex × code1063.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1063.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1063.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1063.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1063.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1063.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1063.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1063.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1063.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1063.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1063.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1063.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1063.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1063.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1063.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1063.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1063.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1063.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1063.extra 4))⟩, Sum.inl 3)]

private theorem increasing1063 : MostafaCompact.increasing (vertices1063.toList.map (vertexKey code1063)) = true := Eq.refl true

private theorem verticesChecked1063 : (letI := codeOrder code1063; vertexVector code1063.Vertex) = vertices1063 :=
  vertexVector_of_increasing code1063 vertices1063 increasing1063

private theorem edgesChecked1063 : ((orderedEdges code1063) == edges1063) = true := Eq.refl true

private theorem adjRaw1063 : ((predecessorsFrom code1063 vertices1063 edges1063).toList == adj1063.toList) = true := Eq.refl true

private theorem adjChecked1063 : (letI := codeOrder code1063; indexedPredecessors code1063.graph) = adj1063 := by
  rw [← predecessorsFrom_eq, verticesChecked1063, beq_iff_eq.mp edgesChecked1063]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1063)

private theorem serial1063 : serialCode code1063 = [17, 288, 308, 562, 562] := Eq.refl [17, 288, 308, 562, 562]

private theorem decoded1063 : decodeKey 4 [17, 288, 308, 562, 562] = some code1063 := by
  rw [← serial1063]
  exact decodeKey_serial code1063 (by decide) (by decide +kernel)

private def code1064 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 0, 3].get⟩

private def adj1064 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 9, 12], [2, 6], [5, 7], [6, 8], [7, 9], [4, 8], [3, 11], [10, 12], [4, 11]]

private def witness1064 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1064 : Vector Nat 13 := #v[0, 22, 61, 56, 44, 25, 16, 12, 15, 23, 12, 2, 8]

private theorem bfs1064 : bfsCheck 13 (adjData adj1064) (witnessData witness1064) = true := Eq.refl true

private theorem scores1064 : scoresCheck 13 2 (witnessData witness1064) scaled1064.toList = true := Eq.refl true

private theorem margin1064 : marginCheck 13 (adjData adj1064) scaled1064.toList = true := Eq.refl true

private def vertices1064 : Vector code1064.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1064.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1064.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1064.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1064.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1064.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1064.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1064.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1064.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1064.extra 4))⟩]

private def edges1064 : List (code1064.Vertex × code1064.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1064.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1064.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1064.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1064.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1064.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1064.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1064.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1064.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1064.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1064.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1064.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1064.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1064.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1064.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1064.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1064.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1064.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1064.extra 4))⟩, Sum.inl 3)]

private theorem increasing1064 : MostafaCompact.increasing (vertices1064.toList.map (vertexKey code1064)) = true := Eq.refl true

private theorem verticesChecked1064 : (letI := codeOrder code1064; vertexVector code1064.Vertex) = vertices1064 :=
  vertexVector_of_increasing code1064 vertices1064 increasing1064

private theorem edgesChecked1064 : ((orderedEdges code1064) == edges1064) = true := Eq.refl true

private theorem adjRaw1064 : ((predecessorsFrom code1064 vertices1064 edges1064).toList == adj1064.toList) = true := Eq.refl true

private theorem adjChecked1064 : (letI := codeOrder code1064; indexedPredecessors code1064.graph) = adj1064 := by
  rw [← predecessorsFrom_eq, verticesChecked1064, beq_iff_eq.mp edgesChecked1064]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1064)

private theorem serial1064 : serialCode code1064 = [17, 288, 309, 560, 563] := Eq.refl [17, 288, 309, 560, 563]

private theorem decoded1064 : decodeKey 4 [17, 288, 309, 560, 563] = some code1064 := by
  rw [← serial1064]
  exact decodeKey_serial code1064 (by decide) (by decide +kernel)

private def code1065 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 5, 1, 2].get⟩

private def adj1065 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [9, 10, 12], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [4, 8], [3, 12], [4, 11]]

private def witness1065 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (6, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1065 : Vector Nat 13 := #v[0, 22, 60, 46, 30, 28, 21, 17, 16, 20, 20, 11, 7]

private theorem bfs1065 : bfsCheck 13 (adjData adj1065) (witnessData witness1065) = true := Eq.refl true

private theorem scores1065 : scoresCheck 13 2 (witnessData witness1065) scaled1065.toList = true := Eq.refl true

private theorem margin1065 : marginCheck 13 (adjData adj1065) scaled1065.toList = true := Eq.refl true

private def vertices1065 : Vector code1065.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1065.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1065.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1065.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1065.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1065.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1065.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1065.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1065.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1065.extra 4))⟩]

private def edges1065 : List (code1065.Vertex × code1065.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1065.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1065.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1065.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1065.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1065.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1065.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1065.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1065.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1065.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1065.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1065.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1065.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1065.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1065.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1065.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1065.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1065.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1065.extra 4))⟩, Sum.inl 3)]

private theorem increasing1065 : MostafaCompact.increasing (vertices1065.toList.map (vertexKey code1065)) = true := Eq.refl true

private theorem verticesChecked1065 : (letI := codeOrder code1065; vertexVector code1065.Vertex) = vertices1065 :=
  vertexVector_of_increasing code1065 vertices1065 increasing1065

private theorem edgesChecked1065 : ((orderedEdges code1065) == edges1065) = true := Eq.refl true

private theorem adjRaw1065 : ((predecessorsFrom code1065 vertices1065 edges1065).toList == adj1065.toList) = true := Eq.refl true

private theorem adjChecked1065 : (letI := codeOrder code1065; indexedPredecessors code1065.graph) = adj1065 := by
  rw [← predecessorsFrom_eq, verticesChecked1065, beq_iff_eq.mp edgesChecked1065]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1065)

private theorem serial1065 : serialCode code1065 = [17, 288, 309, 561, 562] := Eq.refl [17, 288, 309, 561, 562]

private theorem decoded1065 : decodeKey 4 [17, 288, 309, 561, 562] = some code1065 := by
  rw [← serial1065]
  exact decodeKey_serial code1065 (by decide) (by decide +kernel)

private def code1066 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 6, 0, 2].get⟩

private def adj1066 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 10], [3, 11, 12], [2, 6], [5, 7], [6, 8], [7, 9], [8, 12], [3, 11], [4, 10], [4, 9]]

private def witness1066 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (4, 1), (5, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled1066 : Vector Nat 13 := #v[0, 22, 62, 50, 40, 30, 22, 16, 14, 18, 6, 4, 26]

private theorem bfs1066 : bfsCheck 13 (adjData adj1066) (witnessData witness1066) = true := Eq.refl true

private theorem scores1066 : scoresCheck 13 2 (witnessData witness1066) scaled1066.toList = true := Eq.refl true

private theorem margin1066 : marginCheck 13 (adjData adj1066) scaled1066.toList = true := Eq.refl true

private def vertices1066 : Vector code1066.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1066.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1066.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1066.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1066.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1066.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1066.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1066.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1066.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1066.extra 2))⟩]

private def edges1066 : List (code1066.Vertex × code1066.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1066.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1066.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1066.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1066.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1066.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1066.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1066.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1066.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1066.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1066.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1066.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1066.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1066.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1066.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1066.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1066.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1066.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1066.extra 4))⟩, Sum.inl 3)]

private theorem increasing1066 : MostafaCompact.increasing (vertices1066.toList.map (vertexKey code1066)) = true := Eq.refl true

private theorem verticesChecked1066 : (letI := codeOrder code1066; vertexVector code1066.Vertex) = vertices1066 :=
  vertexVector_of_increasing code1066 vertices1066 increasing1066

private theorem edgesChecked1066 : ((orderedEdges code1066) == edges1066) = true := Eq.refl true

private theorem adjRaw1066 : ((predecessorsFrom code1066 vertices1066 edges1066).toList == adj1066.toList) = true := Eq.refl true

private theorem adjChecked1066 : (letI := codeOrder code1066; indexedPredecessors code1066.graph) = adj1066 := by
  rw [← predecessorsFrom_eq, verticesChecked1066, beq_iff_eq.mp edgesChecked1066]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1066)

private theorem serial1066 : serialCode code1066 = [17, 288, 310, 560, 562] := Eq.refl [17, 288, 310, 560, 562]

private theorem decoded1066 : decodeKey 4 [17, 288, 310, 560, 562] = some code1066 := by
  rw [← serial1066]
  exact decodeKey_serial code1066 (by decide) (by decide +kernel)

private def code1067 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 6, 1, 1].get⟩

private def adj1067 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [9, 11, 12], [2, 6], [5, 7], [6, 8], [7, 10], [3, 4], [8, 12], [3, 4], [4, 10]]

private def witness1067 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (7, 3), (4, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 3), (3, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 3), (2, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 3), (1, 1), (4, 2), (1, 1), (3, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (0, 1), (4, 2), (5, 3), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (5, 3)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (5, 3), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 3), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(7, 3), (6, 3), (5, 3), (4, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled1067 : Vector Nat 13 := #v[0, 66, 184, 131, 95, 96, 76, 60, 52, 42, 56, 42, 72]

private theorem bfs1067 : bfsCheck 13 (adjData adj1067) (witnessData witness1067) = true := Eq.refl true

private theorem scores1067 : scoresCheck 13 6 (witnessData witness1067) scaled1067.toList = true := Eq.refl true

private theorem margin1067 : marginCheck 13 (adjData adj1067) scaled1067.toList = true := Eq.refl true

private def vertices1067 : Vector code1067.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1067.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1067.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1067.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1067.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1067.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1067.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1067.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1067.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1067.extra 2))⟩]

private def edges1067 : List (code1067.Vertex × code1067.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1067.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1067.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1067.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1067.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1067.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1067.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1067.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1067.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1067.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1067.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1067.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1067.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1067.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1067.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1067.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1067.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1067.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1067.extra 4))⟩, Sum.inl 3)]

private theorem increasing1067 : MostafaCompact.increasing (vertices1067.toList.map (vertexKey code1067)) = true := Eq.refl true

private theorem verticesChecked1067 : (letI := codeOrder code1067; vertexVector code1067.Vertex) = vertices1067 :=
  vertexVector_of_increasing code1067 vertices1067 increasing1067

private theorem edgesChecked1067 : ((orderedEdges code1067) == edges1067) = true := Eq.refl true

private theorem adjRaw1067 : ((predecessorsFrom code1067 vertices1067 edges1067).toList == adj1067.toList) = true := Eq.refl true

private theorem adjChecked1067 : (letI := codeOrder code1067; indexedPredecessors code1067.graph) = adj1067 := by
  rw [← predecessorsFrom_eq, verticesChecked1067, beq_iff_eq.mp edgesChecked1067]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1067)

private theorem serial1067 : serialCode code1067 = [17, 288, 310, 561, 561] := Eq.refl [17, 288, 310, 561, 561]

private theorem decoded1067 : decodeKey 4 [17, 288, 310, 561, 561] = some code1067 := by
  rw [← serial1067]
  exact decodeKey_serial code1067 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1056).take 12 = [[17, 288, 306, 562, 564], [17, 288, 306, 563, 563], [17, 288, 307, 560, 565], [17, 288, 307, 561, 564], [17, 288, 307, 562, 563], [17, 288, 308, 560, 564], [17, 288, 308, 561, 563], [17, 288, 308, 562, 562], [17, 288, 309, 560, 563], [17, 288, 309, 561, 562], [17, 288, 310, 560, 562], [17, 288, 310, 561, 561]] :=
  Eq.refl [[17, 288, 306, 562, 564], [17, 288, 306, 563, 563], [17, 288, 307, 560, 565], [17, 288, 307, 561, 564], [17, 288, 307, 562, 563], [17, 288, 308, 560, 564], [17, 288, 308, 561, 563], [17, 288, 308, 562, 562], [17, 288, 309, 560, 563], [17, 288, 309, 561, 562], [17, 288, 310, 560, 562], [17, 288, 310, 561, 561]]

theorem slice1056 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1056 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1056 (MostafaFinal.strict_of_compact code1056 adj1056 witness1056
    scaled1056 2 adjChecked1056.symm bfs1056 scores1056 margin1056)
  (scoresOn_cons decoded1057 (MostafaFinal.strict_of_compact code1057 adj1057 witness1057
    scaled1057 6 adjChecked1057.symm bfs1057 scores1057 margin1057)
  (scoresOn_cons decoded1058 (MostafaFinal.strict_of_compact code1058 adj1058 witness1058
    scaled1058 2 adjChecked1058.symm bfs1058 scores1058 margin1058)
  (scoresOn_cons decoded1059 (MostafaFinal.strict_of_compact code1059 adj1059 witness1059
    scaled1059 2 adjChecked1059.symm bfs1059 scores1059 margin1059)
  (scoresOn_cons decoded1060 (MostafaFinal.strict_of_compact code1060 adj1060 witness1060
    scaled1060 2 adjChecked1060.symm bfs1060 scores1060 margin1060)
  (scoresOn_cons decoded1061 (MostafaFinal.strict_of_compact code1061 adj1061 witness1061
    scaled1061 2 adjChecked1061.symm bfs1061 scores1061 margin1061)
  (scoresOn_cons decoded1062 (MostafaFinal.strict_of_compact code1062 adj1062 witness1062
    scaled1062 6 adjChecked1062.symm bfs1062 scores1062 margin1062)
  (scoresOn_cons decoded1063 (MostafaFinal.strict_of_compact code1063 adj1063 witness1063
    scaled1063 2 adjChecked1063.symm bfs1063 scores1063 margin1063)
  (scoresOn_cons decoded1064 (MostafaFinal.strict_of_compact code1064 adj1064 witness1064
    scaled1064 2 adjChecked1064.symm bfs1064 scores1064 margin1064)
  (scoresOn_cons decoded1065 (MostafaFinal.strict_of_compact code1065 adj1065 witness1065
    scaled1065 2 adjChecked1065.symm bfs1065 scores1065 margin1065)
  (scoresOn_cons decoded1066 (MostafaFinal.strict_of_compact code1066 adj1066 witness1066
    scaled1066 2 adjChecked1066.symm bfs1066 scores1066 margin1066)
  (scoresOn_cons decoded1067 (MostafaFinal.strict_of_compact code1067 adj1067 witness1067
    scaled1067 6 adjChecked1067.symm bfs1067 scores1067 margin1067)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1056N12
