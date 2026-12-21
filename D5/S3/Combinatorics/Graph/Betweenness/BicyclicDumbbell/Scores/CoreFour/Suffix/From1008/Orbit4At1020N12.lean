/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1020N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1020 through 1031. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1020N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1020 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 3, 3].get⟩

private def adj1020 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 7, 10], [1, 2], [6, 9, 12], [1, 6], [4, 5], [2, 8], [7, 9], [4, 8], [2, 11], [10, 12], [4, 11]]

private def witness1020 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1020 : Vector Nat 13 := #v[0, 36, 41, 28, 37, 22, 24, 17, 13, 15, 17, 13, 15]

private theorem bfs1020 : bfsCheck 13 (adjData adj1020) (witnessData witness1020) = true := Eq.refl true

private theorem scores1020 : scoresCheck 13 2 (witnessData witness1020) scaled1020.toList = true := Eq.refl true

private theorem margin1020 : marginCheck 13 (adjData adj1020) scaled1020.toList = true := Eq.refl true

private def vertices1020 : Vector code1020.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1020.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1020.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1020.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1020.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1020.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1020.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1020.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1020.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1020.extra 4))⟩]

private def edges1020 : List (code1020.Vertex × code1020.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1020.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1020.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1020.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1020.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1020.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1020.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1020.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1020.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1020.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1020.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1020.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1020.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1020.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1020.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1020.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1020.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1020.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1020.extra 4))⟩, Sum.inl 3)]

private theorem increasing1020 : MostafaCompact.increasing (vertices1020.toList.map (vertexKey code1020)) = true := Eq.refl true

private theorem verticesChecked1020 : (letI := codeOrder code1020; vertexVector code1020.Vertex) = vertices1020 :=
  vertexVector_of_increasing code1020 vertices1020 increasing1020

private theorem edgesChecked1020 : ((orderedEdges code1020) == edges1020) = true := Eq.refl true

private theorem adjRaw1020 : ((predecessorsFrom code1020 vertices1020 edges1020).toList == adj1020.toList) = true := Eq.refl true

private theorem adjChecked1020 : (letI := codeOrder code1020; indexedPredecessors code1020.graph) = adj1020 := by
  rw [← predecessorsFrom_eq, verticesChecked1020, beq_iff_eq.mp edgesChecked1020]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1020)

private theorem serial1020 : serialCode code1020 = [16, 289, 306, 563, 563] := Eq.refl [16, 289, 306, 563, 563]

private theorem decoded1020 : decodeKey 4 [16, 289, 306, 563, 563] = some code1020 := by
  rw [← serial1020]
  exact decodeKey_serial code1020 (by decide) (by decide +kernel)

private def code1021 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 0, 5].get⟩

private def adj1021 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 7, 12], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1021 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1021 : Vector Nat 13 := #v[0, 33, 57, 35, 49, 10, 13, 21, 25, 13, 6, 11, 23]

private theorem bfs1021 : bfsCheck 13 (adjData adj1021) (witnessData witness1021) = true := Eq.refl true

private theorem scores1021 : scoresCheck 13 2 (witnessData witness1021) scaled1021.toList = true := Eq.refl true

private theorem margin1021 : marginCheck 13 (adjData adj1021) scaled1021.toList = true := Eq.refl true

private def vertices1021 : Vector code1021.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1021.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1021.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1021.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1021.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1021.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1021.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1021.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1021.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1021.extra 4))⟩]

private def edges1021 : List (code1021.Vertex × code1021.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1021.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1021.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1021.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1021.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1021.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1021.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1021.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1021.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1021.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1021.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1021.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1021.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1021.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1021.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1021.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1021.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1021.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1021.extra 4))⟩, Sum.inl 3)]

private theorem increasing1021 : MostafaCompact.increasing (vertices1021.toList.map (vertexKey code1021)) = true := Eq.refl true

private theorem verticesChecked1021 : (letI := codeOrder code1021; vertexVector code1021.Vertex) = vertices1021 :=
  vertexVector_of_increasing code1021 vertices1021 increasing1021

private theorem edgesChecked1021 : ((orderedEdges code1021) == edges1021) = true := Eq.refl true

private theorem adjRaw1021 : ((predecessorsFrom code1021 vertices1021 edges1021).toList == adj1021.toList) = true := Eq.refl true

private theorem adjChecked1021 : (letI := codeOrder code1021; indexedPredecessors code1021.graph) = adj1021 := by
  rw [← predecessorsFrom_eq, verticesChecked1021, beq_iff_eq.mp edgesChecked1021]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1021)

private theorem serial1021 : serialCode code1021 = [16, 289, 307, 560, 565] := Eq.refl [16, 289, 307, 560, 565]

private theorem decoded1021 : decodeKey 4 [16, 289, 307, 560, 565] = some code1021 := by
  rw [← serial1021]
  exact decodeKey_serial code1021 (by decide) (by decide +kernel)

private def code1022 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 1, 4].get⟩

private def adj1022 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [7, 8, 12], [1, 6], [5, 7], [4, 6], [2, 4], [2, 10], [9, 11], [10, 12], [4, 11]]

private def witness1022 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1022 : Vector Nat 13 := #v[0, 36, 48, 33, 40, 17, 18, 23, 21, 20, 12, 10, 16]

private theorem bfs1022 : bfsCheck 13 (adjData adj1022) (witnessData witness1022) = true := Eq.refl true

private theorem scores1022 : scoresCheck 13 2 (witnessData witness1022) scaled1022.toList = true := Eq.refl true

private theorem margin1022 : marginCheck 13 (adjData adj1022) scaled1022.toList = true := Eq.refl true

private def vertices1022 : Vector code1022.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1022.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1022.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1022.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1022.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1022.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1022.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1022.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1022.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1022.extra 4))⟩]

private def edges1022 : List (code1022.Vertex × code1022.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1022.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1022.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1022.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1022.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1022.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1022.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1022.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1022.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1022.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1022.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1022.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1022.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1022.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1022.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1022.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1022.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1022.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1022.extra 4))⟩, Sum.inl 3)]

private theorem increasing1022 : MostafaCompact.increasing (vertices1022.toList.map (vertexKey code1022)) = true := Eq.refl true

private theorem verticesChecked1022 : (letI := codeOrder code1022; vertexVector code1022.Vertex) = vertices1022 :=
  vertexVector_of_increasing code1022 vertices1022 increasing1022

private theorem edgesChecked1022 : ((orderedEdges code1022) == edges1022) = true := Eq.refl true

private theorem adjRaw1022 : ((predecessorsFrom code1022 vertices1022 edges1022).toList == adj1022.toList) = true := Eq.refl true

private theorem adjChecked1022 : (letI := codeOrder code1022; indexedPredecessors code1022.graph) = adj1022 := by
  rw [← predecessorsFrom_eq, verticesChecked1022, beq_iff_eq.mp edgesChecked1022]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1022)

private theorem serial1022 : serialCode code1022 = [16, 289, 307, 561, 564] := Eq.refl [16, 289, 307, 561, 564]

private theorem decoded1022 : decodeKey 4 [16, 289, 307, 561, 564] = some code1022 := by
  rw [← serial1022]
  exact decodeKey_serial code1022 (by decide) (by decide +kernel)

private def code1023 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 2, 3].get⟩

private def adj1023 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 8, 10], [1, 2], [7, 9, 12], [1, 6], [5, 7], [4, 6], [2, 9], [4, 8], [2, 11], [10, 12], [4, 11]]

private def witness1023 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1023 : Vector Nat 13 := #v[0, 38, 42, 32, 34, 21, 21, 24, 16, 14, 17, 13, 14]

private theorem bfs1023 : bfsCheck 13 (adjData adj1023) (witnessData witness1023) = true := Eq.refl true

private theorem scores1023 : scoresCheck 13 2 (witnessData witness1023) scaled1023.toList = true := Eq.refl true

private theorem margin1023 : marginCheck 13 (adjData adj1023) scaled1023.toList = true := Eq.refl true

private def vertices1023 : Vector code1023.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1023.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1023.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1023.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1023.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1023.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1023.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1023.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1023.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1023.extra 4))⟩]

private def edges1023 : List (code1023.Vertex × code1023.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1023.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1023.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1023.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1023.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1023.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1023.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1023.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1023.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1023.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1023.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1023.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1023.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1023.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1023.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1023.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1023.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1023.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1023.extra 4))⟩, Sum.inl 3)]

private theorem increasing1023 : MostafaCompact.increasing (vertices1023.toList.map (vertexKey code1023)) = true := Eq.refl true

private theorem verticesChecked1023 : (letI := codeOrder code1023; vertexVector code1023.Vertex) = vertices1023 :=
  vertexVector_of_increasing code1023 vertices1023 increasing1023

private theorem edgesChecked1023 : ((orderedEdges code1023) == edges1023) = true := Eq.refl true

private theorem adjRaw1023 : ((predecessorsFrom code1023 vertices1023 edges1023).toList == adj1023.toList) = true := Eq.refl true

private theorem adjChecked1023 : (letI := codeOrder code1023; indexedPredecessors code1023.graph) = adj1023 := by
  rw [← predecessorsFrom_eq, verticesChecked1023, beq_iff_eq.mp edgesChecked1023]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1023)

private theorem serial1023 : serialCode code1023 = [16, 289, 307, 562, 563] := Eq.refl [16, 289, 307, 562, 563]

private theorem decoded1023 : decodeKey 4 [16, 289, 307, 562, 563] = some code1023 := by
  rw [← serial1023]
  exact decodeKey_serial code1023 (by decide) (by decide +kernel)

private def code1024 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 0, 4].get⟩

private def adj1024 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 8, 12], [1, 6], [5, 7], [6, 8], [4, 7], [2, 10], [9, 11], [10, 12], [4, 11]]

private def witness1024 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 1), (6, 3), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1024 : Vector Nat 13 := #v[0, 117, 167, 114, 146, 47, 41, 54, 75, 57, 23, 20, 51]

private theorem bfs1024 : bfsCheck 13 (adjData adj1024) (witnessData witness1024) = true := Eq.refl true

private theorem scores1024 : scoresCheck 13 6 (witnessData witness1024) scaled1024.toList = true := Eq.refl true

private theorem margin1024 : marginCheck 13 (adjData adj1024) scaled1024.toList = true := Eq.refl true

private def vertices1024 : Vector code1024.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1024.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1024.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1024.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1024.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1024.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1024.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1024.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1024.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1024.extra 4))⟩]

private def edges1024 : List (code1024.Vertex × code1024.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1024.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1024.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1024.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1024.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1024.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1024.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1024.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1024.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1024.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1024.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1024.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1024.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1024.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1024.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1024.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1024.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1024.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1024.extra 4))⟩, Sum.inl 3)]

private theorem increasing1024 : MostafaCompact.increasing (vertices1024.toList.map (vertexKey code1024)) = true := Eq.refl true

private theorem verticesChecked1024 : (letI := codeOrder code1024; vertexVector code1024.Vertex) = vertices1024 :=
  vertexVector_of_increasing code1024 vertices1024 increasing1024

private theorem edgesChecked1024 : ((orderedEdges code1024) == edges1024) = true := Eq.refl true

private theorem adjRaw1024 : ((predecessorsFrom code1024 vertices1024 edges1024).toList == adj1024.toList) = true := Eq.refl true

private theorem adjChecked1024 : (letI := codeOrder code1024; indexedPredecessors code1024.graph) = adj1024 := by
  rw [← predecessorsFrom_eq, verticesChecked1024, beq_iff_eq.mp edgesChecked1024]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1024)

private theorem serial1024 : serialCode code1024 = [16, 289, 308, 560, 564] := Eq.refl [16, 289, 308, 560, 564]

private theorem decoded1024 : decodeKey 4 [16, 289, 308, 560, 564] = some code1024 := by
  rw [← serial1024]
  exact decodeKey_serial code1024 (by decide) (by decide +kernel)

private def code1025 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 1, 3].get⟩

private def adj1025 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 9, 10], [1, 2], [8, 9, 12], [1, 6], [5, 7], [6, 8], [4, 7], [2, 4], [2, 11], [10, 12], [4, 11]]

private def witness1025 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 2), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1025 : Vector Nat 13 := #v[0, 40, 46, 36, 37, 20, 18, 20, 24, 21, 15, 9, 12]

private theorem bfs1025 : bfsCheck 13 (adjData adj1025) (witnessData witness1025) = true := Eq.refl true

private theorem scores1025 : scoresCheck 13 2 (witnessData witness1025) scaled1025.toList = true := Eq.refl true

private theorem margin1025 : marginCheck 13 (adjData adj1025) scaled1025.toList = true := Eq.refl true

private def vertices1025 : Vector code1025.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1025.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1025.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1025.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1025.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1025.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1025.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1025.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1025.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1025.extra 4))⟩]

private def edges1025 : List (code1025.Vertex × code1025.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1025.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1025.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1025.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1025.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1025.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1025.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1025.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1025.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1025.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1025.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1025.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1025.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1025.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1025.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1025.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1025.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1025.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1025.extra 4))⟩, Sum.inl 3)]

private theorem increasing1025 : MostafaCompact.increasing (vertices1025.toList.map (vertexKey code1025)) = true := Eq.refl true

private theorem verticesChecked1025 : (letI := codeOrder code1025; vertexVector code1025.Vertex) = vertices1025 :=
  vertexVector_of_increasing code1025 vertices1025 increasing1025

private theorem edgesChecked1025 : ((orderedEdges code1025) == edges1025) = true := Eq.refl true

private theorem adjRaw1025 : ((predecessorsFrom code1025 vertices1025 edges1025).toList == adj1025.toList) = true := Eq.refl true

private theorem adjChecked1025 : (letI := codeOrder code1025; indexedPredecessors code1025.graph) = adj1025 := by
  rw [← predecessorsFrom_eq, verticesChecked1025, beq_iff_eq.mp edgesChecked1025]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1025)

private theorem serial1025 : serialCode code1025 = [16, 289, 308, 561, 563] := Eq.refl [16, 289, 308, 561, 563]

private theorem decoded1025 : decodeKey 4 [16, 289, 308, 561, 563] = some code1025 := by
  rw [← serial1025]
  exact decodeKey_serial code1025 (by decide) (by decide +kernel)

private def code1026 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 2, 2].get⟩

private def adj1026 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [8, 10, 12], [1, 6], [5, 7], [6, 8], [4, 7], [2, 10], [4, 9], [2, 12], [4, 11]]

private def witness1026 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 3), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 3), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 3), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(6, 3), (5, 3), (3, 2), (4, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (5, 3), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 3), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1026 : Vector Nat 13 := #v[0, 124, 126, 106, 98, 68, 62, 66, 74, 47, 41, 47, 41]

private theorem bfs1026 : bfsCheck 13 (adjData adj1026) (witnessData witness1026) = true := Eq.refl true

private theorem scores1026 : scoresCheck 13 6 (witnessData witness1026) scaled1026.toList = true := Eq.refl true

private theorem margin1026 : marginCheck 13 (adjData adj1026) scaled1026.toList = true := Eq.refl true

private def vertices1026 : Vector code1026.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1026.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1026.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1026.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1026.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1026.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1026.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1026.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1026.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1026.extra 4))⟩]

private def edges1026 : List (code1026.Vertex × code1026.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1026.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1026.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1026.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1026.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1026.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1026.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1026.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1026.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1026.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1026.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1026.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1026.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1026.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1026.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1026.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1026.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1026.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1026.extra 4))⟩, Sum.inl 3)]

private theorem increasing1026 : MostafaCompact.increasing (vertices1026.toList.map (vertexKey code1026)) = true := Eq.refl true

private theorem verticesChecked1026 : (letI := codeOrder code1026; vertexVector code1026.Vertex) = vertices1026 :=
  vertexVector_of_increasing code1026 vertices1026 increasing1026

private theorem edgesChecked1026 : ((orderedEdges code1026) == edges1026) = true := Eq.refl true

private theorem adjRaw1026 : ((predecessorsFrom code1026 vertices1026 edges1026).toList == adj1026.toList) = true := Eq.refl true

private theorem adjChecked1026 : (letI := codeOrder code1026; indexedPredecessors code1026.graph) = adj1026 := by
  rw [← predecessorsFrom_eq, verticesChecked1026, beq_iff_eq.mp edgesChecked1026]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1026)

private theorem serial1026 : serialCode code1026 = [16, 289, 308, 562, 562] := Eq.refl [16, 289, 308, 562, 562]

private theorem decoded1026 : decodeKey 4 [16, 289, 308, 562, 562] = some code1026 := by
  rw [← serial1026]
  exact decodeKey_serial code1026 (by decide) (by decide +kernel)

private def code1027 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 0, 3].get⟩

private def adj1027 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 9, 12], [1, 6], [5, 7], [6, 8], [7, 9], [4, 8], [2, 11], [10, 12], [4, 11]]

private def witness1027 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1027 : Vector Nat 13 := #v[0, 43, 51, 39, 45, 21, 16, 17, 21, 27, 11, 2, 9]

private theorem bfs1027 : bfsCheck 13 (adjData adj1027) (witnessData witness1027) = true := Eq.refl true

private theorem scores1027 : scoresCheck 13 2 (witnessData witness1027) scaled1027.toList = true := Eq.refl true

private theorem margin1027 : marginCheck 13 (adjData adj1027) scaled1027.toList = true := Eq.refl true

private def vertices1027 : Vector code1027.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1027.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1027.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1027.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1027.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1027.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1027.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1027.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1027.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1027.extra 4))⟩]

private def edges1027 : List (code1027.Vertex × code1027.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1027.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1027.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1027.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1027.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1027.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1027.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1027.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1027.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1027.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1027.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1027.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1027.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1027.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1027.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1027.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1027.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1027.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1027.extra 4))⟩, Sum.inl 3)]

private theorem increasing1027 : MostafaCompact.increasing (vertices1027.toList.map (vertexKey code1027)) = true := Eq.refl true

private theorem verticesChecked1027 : (letI := codeOrder code1027; vertexVector code1027.Vertex) = vertices1027 :=
  vertexVector_of_increasing code1027 vertices1027 increasing1027

private theorem edgesChecked1027 : ((orderedEdges code1027) == edges1027) = true := Eq.refl true

private theorem adjRaw1027 : ((predecessorsFrom code1027 vertices1027 edges1027).toList == adj1027.toList) = true := Eq.refl true

private theorem adjChecked1027 : (letI := codeOrder code1027; indexedPredecessors code1027.graph) = adj1027 := by
  rw [← predecessorsFrom_eq, verticesChecked1027, beq_iff_eq.mp edgesChecked1027]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1027)

private theorem serial1027 : serialCode code1027 = [16, 289, 309, 560, 563] := Eq.refl [16, 289, 309, 560, 563]

private theorem decoded1027 : decodeKey 4 [16, 289, 309, 560, 563] = some code1027 := by
  rw [← serial1027]
  exact decodeKey_serial code1027 (by decide) (by decide +kernel)

private def code1028 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 1, 2].get⟩

private def adj1028 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [9, 10, 12], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [4, 8], [2, 12], [4, 11]]

private def witness1028 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1028 : Vector Nat 13 := #v[0, 44, 41, 37, 33, 25, 21, 21, 23, 19, 26, 10, 8]

private theorem bfs1028 : bfsCheck 13 (adjData adj1028) (witnessData witness1028) = true := Eq.refl true

private theorem scores1028 : scoresCheck 13 2 (witnessData witness1028) scaled1028.toList = true := Eq.refl true

private theorem margin1028 : marginCheck 13 (adjData adj1028) scaled1028.toList = true := Eq.refl true

private def vertices1028 : Vector code1028.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1028.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1028.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1028.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1028.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1028.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1028.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1028.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1028.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1028.extra 4))⟩]

private def edges1028 : List (code1028.Vertex × code1028.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1028.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1028.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1028.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1028.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1028.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1028.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1028.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1028.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1028.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1028.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1028.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1028.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1028.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1028.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1028.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1028.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1028.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1028.extra 4))⟩, Sum.inl 3)]

private theorem increasing1028 : MostafaCompact.increasing (vertices1028.toList.map (vertexKey code1028)) = true := Eq.refl true

private theorem verticesChecked1028 : (letI := codeOrder code1028; vertexVector code1028.Vertex) = vertices1028 :=
  vertexVector_of_increasing code1028 vertices1028 increasing1028

private theorem edgesChecked1028 : ((orderedEdges code1028) == edges1028) = true := Eq.refl true

private theorem adjRaw1028 : ((predecessorsFrom code1028 vertices1028 edges1028).toList == adj1028.toList) = true := Eq.refl true

private theorem adjChecked1028 : (letI := codeOrder code1028; indexedPredecessors code1028.graph) = adj1028 := by
  rw [← predecessorsFrom_eq, verticesChecked1028, beq_iff_eq.mp edgesChecked1028]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1028)

private theorem serial1028 : serialCode code1028 = [16, 289, 309, 561, 562] := Eq.refl [16, 289, 309, 561, 562]

private theorem decoded1028 : decodeKey 4 [16, 289, 309, 561, 562] = some code1028 := by
  rw [← serial1028]
  exact decodeKey_serial code1028 (by decide) (by decide +kernel)

private def code1029 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 6, 0, 2].get⟩

private def adj1029 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 11, 12], [1, 6], [5, 7], [6, 8], [7, 9], [8, 12], [2, 11], [4, 10], [4, 9]]

private def witness1029 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 3), (4, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 3), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled1029 : Vector Nat 13 := #v[0, 138, 137, 117, 122, 81, 65, 59, 63, 72, 17, 14, 87]

private theorem bfs1029 : bfsCheck 13 (adjData adj1029) (witnessData witness1029) = true := Eq.refl true

private theorem scores1029 : scoresCheck 13 6 (witnessData witness1029) scaled1029.toList = true := Eq.refl true

private theorem margin1029 : marginCheck 13 (adjData adj1029) scaled1029.toList = true := Eq.refl true

private def vertices1029 : Vector code1029.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1029.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1029.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1029.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1029.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1029.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1029.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1029.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1029.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1029.extra 2))⟩]

private def edges1029 : List (code1029.Vertex × code1029.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1029.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1029.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1029.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1029.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1029.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1029.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1029.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1029.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1029.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1029.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1029.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1029.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1029.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1029.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1029.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1029.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1029.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1029.extra 4))⟩, Sum.inl 3)]

private theorem increasing1029 : MostafaCompact.increasing (vertices1029.toList.map (vertexKey code1029)) = true := Eq.refl true

private theorem verticesChecked1029 : (letI := codeOrder code1029; vertexVector code1029.Vertex) = vertices1029 :=
  vertexVector_of_increasing code1029 vertices1029 increasing1029

private theorem edgesChecked1029 : ((orderedEdges code1029) == edges1029) = true := Eq.refl true

private theorem adjRaw1029 : ((predecessorsFrom code1029 vertices1029 edges1029).toList == adj1029.toList) = true := Eq.refl true

private theorem adjChecked1029 : (letI := codeOrder code1029; indexedPredecessors code1029.graph) = adj1029 := by
  rw [← predecessorsFrom_eq, verticesChecked1029, beq_iff_eq.mp edgesChecked1029]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1029)

private theorem serial1029 : serialCode code1029 = [16, 289, 310, 560, 562] := Eq.refl [16, 289, 310, 560, 562]

private theorem decoded1029 : decodeKey 4 [16, 289, 310, 560, 562] = some code1029 := by
  rw [← serial1029]
  exact decodeKey_serial code1029 (by decide) (by decide +kernel)

private def code1030 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 6, 1, 1].get⟩

private def adj1030 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [9, 11, 12], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [8, 12], [2, 4], [4, 10]]

private def witness1030 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (4, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (3, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (5, 2), (2, 1), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (5, 2), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 2), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled1030 : Vector Nat 13 := #v[0, 46, 37, 36, 31, 30, 26, 24, 24, 12, 24, 12, 26]

private theorem bfs1030 : bfsCheck 13 (adjData adj1030) (witnessData witness1030) = true := Eq.refl true

private theorem scores1030 : scoresCheck 13 2 (witnessData witness1030) scaled1030.toList = true := Eq.refl true

private theorem margin1030 : marginCheck 13 (adjData adj1030) scaled1030.toList = true := Eq.refl true

private def vertices1030 : Vector code1030.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1030.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1030.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1030.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1030.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1030.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1030.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1030.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1030.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1030.extra 2))⟩]

private def edges1030 : List (code1030.Vertex × code1030.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1030.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1030.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1030.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1030.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1030.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1030.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1030.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1030.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1030.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1030.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1030.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1030.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1030.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1030.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1030.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1030.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1030.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1030.extra 4))⟩, Sum.inl 3)]

private theorem increasing1030 : MostafaCompact.increasing (vertices1030.toList.map (vertexKey code1030)) = true := Eq.refl true

private theorem verticesChecked1030 : (letI := codeOrder code1030; vertexVector code1030.Vertex) = vertices1030 :=
  vertexVector_of_increasing code1030 vertices1030 increasing1030

private theorem edgesChecked1030 : ((orderedEdges code1030) == edges1030) = true := Eq.refl true

private theorem adjRaw1030 : ((predecessorsFrom code1030 vertices1030 edges1030).toList == adj1030.toList) = true := Eq.refl true

private theorem adjChecked1030 : (letI := codeOrder code1030; indexedPredecessors code1030.graph) = adj1030 := by
  rw [← predecessorsFrom_eq, verticesChecked1030, beq_iff_eq.mp edgesChecked1030]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1030)

private theorem serial1030 : serialCode code1030 = [16, 289, 310, 561, 561] := Eq.refl [16, 289, 310, 561, 561]

private theorem decoded1030 : decodeKey 4 [16, 289, 310, 561, 561] = some code1030 := by
  rw [← serial1030]
  exact decodeKey_serial code1030 (by decide) (by decide +kernel)

private def code1031 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 0, 5].get⟩

private def adj1031 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 7, 12], [2, 3], [1, 7], [4, 6], [2, 9], [8, 10], [9, 11], [10, 12], [4, 11]]

private def witness1031 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1031 : Vector Nat 13 := #v[0, 28, 50, 20, 50, 28, 20, 28, 24, 12, 6, 12, 24]

private theorem bfs1031 : bfsCheck 13 (adjData adj1031) (witnessData witness1031) = true := Eq.refl true

private theorem scores1031 : scoresCheck 13 2 (witnessData witness1031) scaled1031.toList = true := Eq.refl true

private theorem margin1031 : marginCheck 13 (adjData adj1031) scaled1031.toList = true := Eq.refl true

private def vertices1031 : Vector code1031.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1031.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1031.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1031.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1031.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1031.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1031.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1031.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1031.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1031.extra 4))⟩]

private def edges1031 : List (code1031.Vertex × code1031.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1031.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1031.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1031.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1031.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1031.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1031.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1031.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1031.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1031.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1031.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1031.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1031.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1031.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1031.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1031.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1031.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1031.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1031.extra 4))⟩, Sum.inl 3)]

private theorem increasing1031 : MostafaCompact.increasing (vertices1031.toList.map (vertexKey code1031)) = true := Eq.refl true

private theorem verticesChecked1031 : (letI := codeOrder code1031; vertexVector code1031.Vertex) = vertices1031 :=
  vertexVector_of_increasing code1031 vertices1031 increasing1031

private theorem edgesChecked1031 : ((orderedEdges code1031) == edges1031) = true := Eq.refl true

private theorem adjRaw1031 : ((predecessorsFrom code1031 vertices1031 edges1031).toList == adj1031.toList) = true := Eq.refl true

private theorem adjChecked1031 : (letI := codeOrder code1031; indexedPredecessors code1031.graph) = adj1031 := by
  rw [← predecessorsFrom_eq, verticesChecked1031, beq_iff_eq.mp edgesChecked1031]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1031)

private theorem serial1031 : serialCode code1031 = [16, 290, 306, 560, 565] := Eq.refl [16, 290, 306, 560, 565]

private theorem decoded1031 : decodeKey 4 [16, 290, 306, 560, 565] = some code1031 := by
  rw [← serial1031]
  exact decodeKey_serial code1031 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1020).take 12 = [[16, 289, 306, 563, 563], [16, 289, 307, 560, 565], [16, 289, 307, 561, 564], [16, 289, 307, 562, 563], [16, 289, 308, 560, 564], [16, 289, 308, 561, 563], [16, 289, 308, 562, 562], [16, 289, 309, 560, 563], [16, 289, 309, 561, 562], [16, 289, 310, 560, 562], [16, 289, 310, 561, 561], [16, 290, 306, 560, 565]] :=
  Eq.refl [[16, 289, 306, 563, 563], [16, 289, 307, 560, 565], [16, 289, 307, 561, 564], [16, 289, 307, 562, 563], [16, 289, 308, 560, 564], [16, 289, 308, 561, 563], [16, 289, 308, 562, 562], [16, 289, 309, 560, 563], [16, 289, 309, 561, 562], [16, 289, 310, 560, 562], [16, 289, 310, 561, 561], [16, 290, 306, 560, 565]]

theorem slice1020 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1020 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1020 (MostafaFinal.strict_of_compact code1020 adj1020 witness1020
    scaled1020 2 adjChecked1020.symm bfs1020 scores1020 margin1020)
  (scoresOn_cons decoded1021 (MostafaFinal.strict_of_compact code1021 adj1021 witness1021
    scaled1021 2 adjChecked1021.symm bfs1021 scores1021 margin1021)
  (scoresOn_cons decoded1022 (MostafaFinal.strict_of_compact code1022 adj1022 witness1022
    scaled1022 2 adjChecked1022.symm bfs1022 scores1022 margin1022)
  (scoresOn_cons decoded1023 (MostafaFinal.strict_of_compact code1023 adj1023 witness1023
    scaled1023 2 adjChecked1023.symm bfs1023 scores1023 margin1023)
  (scoresOn_cons decoded1024 (MostafaFinal.strict_of_compact code1024 adj1024 witness1024
    scaled1024 6 adjChecked1024.symm bfs1024 scores1024 margin1024)
  (scoresOn_cons decoded1025 (MostafaFinal.strict_of_compact code1025 adj1025 witness1025
    scaled1025 2 adjChecked1025.symm bfs1025 scores1025 margin1025)
  (scoresOn_cons decoded1026 (MostafaFinal.strict_of_compact code1026 adj1026 witness1026
    scaled1026 6 adjChecked1026.symm bfs1026 scores1026 margin1026)
  (scoresOn_cons decoded1027 (MostafaFinal.strict_of_compact code1027 adj1027 witness1027
    scaled1027 2 adjChecked1027.symm bfs1027 scores1027 margin1027)
  (scoresOn_cons decoded1028 (MostafaFinal.strict_of_compact code1028 adj1028 witness1028
    scaled1028 2 adjChecked1028.symm bfs1028 scores1028 margin1028)
  (scoresOn_cons decoded1029 (MostafaFinal.strict_of_compact code1029 adj1029 witness1029
    scaled1029 6 adjChecked1029.symm bfs1029 scores1029 margin1029)
  (scoresOn_cons decoded1030 (MostafaFinal.strict_of_compact code1030 adj1030 witness1030
    scaled1030 2 adjChecked1030.symm bfs1030 scores1030 margin1030)
  (scoresOn_cons decoded1031 (MostafaFinal.strict_of_compact code1031 adj1031 witness1031
    scaled1031 2 adjChecked1031.symm bfs1031 scores1031 margin1031)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1020N12
