/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1212N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1212 through 1223. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1212N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1212 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 3, 5].get⟩

private def adj1212 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 9], [1, 2], [5, 8, 13], [1, 4], [2, 7], [6, 8], [4, 7], [2, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1212 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 3), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 3), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1212 : Vector Nat 14 := #v[0, 121, 145, 85, 145, 85, 58, 49, 58, 83, 61, 52, 61, 83]

private theorem bfs1212 : bfsCheck 14 (adjData adj1212) (witnessData witness1212) = true := Eq.refl true

private theorem scores1212 : scoresCheck 14 6 (witnessData witness1212) scaled1212.toList = true := Eq.refl true

private theorem margin1212 : marginCheck 14 (adjData adj1212) scaled1212.toList = true := Eq.refl true

private def vertices1212 : Vector code1212.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1212.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1212.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1212.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1212.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1212.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1212.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1212.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1212.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1212.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1212.extra 4))⟩]

private def edges1212 : List (code1212.Vertex × code1212.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1212.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1212.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1212.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1212.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1212.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1212.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1212.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1212.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1212.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1212.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1212.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1212.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1212.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1212.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1212.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1212.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1212.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1212.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1212.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1212.extra 4))⟩, Sum.inl 3)]

private theorem increasing1212 : MostafaCompact.increasing (vertices1212.toList.map (vertexKey code1212)) = true := Eq.refl true

private theorem verticesChecked1212 : (letI := codeOrder code1212; vertexVector code1212.Vertex) = vertices1212 :=
  vertexVector_of_increasing code1212 vertices1212 increasing1212

private theorem edgesChecked1212 : ((orderedEdges code1212) == edges1212) = true := Eq.refl true

private theorem adjRaw1212 : ((predecessorsFrom code1212 vertices1212 edges1212).toList == adj1212.toList) = true := Eq.refl true

private theorem adjChecked1212 : (letI := codeOrder code1212; indexedPredecessors code1212.graph) = adj1212 := by
  rw [← predecessorsFrom_eq, verticesChecked1212, beq_iff_eq.mp edgesChecked1212]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1212)

private theorem serial1212 : serialCode code1212 = [16, 289, 305, 563, 565] := Eq.refl [16, 289, 305, 563, 565]

private theorem decoded1212 : decodeKey 4 [16, 289, 305, 563, 565] = some code1212 := by
  rw [← serial1212]
  exact decodeKey_serial code1212 (by decide) (by decide +kernel)

private def code1213 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 4, 4].get⟩

private def adj1213 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 6, 10], [1, 2], [5, 9, 13], [1, 4], [2, 7], [6, 8], [7, 9], [4, 8], [2, 11], [10, 12], [11, 13], [4, 12]]

private def witness1213 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1213 : Vector Nat 14 := #v[0, 40, 48, 28, 48, 28, 23, 17, 17, 23, 23, 17, 17, 23]

private theorem bfs1213 : bfsCheck 14 (adjData adj1213) (witnessData witness1213) = true := Eq.refl true

private theorem scores1213 : scoresCheck 14 2 (witnessData witness1213) scaled1213.toList = true := Eq.refl true

private theorem margin1213 : marginCheck 14 (adjData adj1213) scaled1213.toList = true := Eq.refl true

private def vertices1213 : Vector code1213.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1213.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1213.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1213.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1213.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1213.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1213.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1213.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1213.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1213.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1213.extra 4))⟩]

private def edges1213 : List (code1213.Vertex × code1213.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1213.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1213.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1213.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1213.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1213.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1213.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1213.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1213.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1213.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1213.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1213.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1213.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1213.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1213.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1213.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1213.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1213.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1213.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1213.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1213.extra 4))⟩, Sum.inl 3)]

private theorem increasing1213 : MostafaCompact.increasing (vertices1213.toList.map (vertexKey code1213)) = true := Eq.refl true

private theorem verticesChecked1213 : (letI := codeOrder code1213; vertexVector code1213.Vertex) = vertices1213 :=
  vertexVector_of_increasing code1213 vertices1213 increasing1213

private theorem edgesChecked1213 : ((orderedEdges code1213) == edges1213) = true := Eq.refl true

private theorem adjRaw1213 : ((predecessorsFrom code1213 vertices1213 edges1213).toList == adj1213.toList) = true := Eq.refl true

private theorem adjChecked1213 : (letI := codeOrder code1213; indexedPredecessors code1213.graph) = adj1213 := by
  rw [← predecessorsFrom_eq, verticesChecked1213, beq_iff_eq.mp edgesChecked1213]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1213)

private theorem serial1213 : serialCode code1213 = [16, 289, 305, 564, 564] := Eq.refl [16, 289, 305, 564, 564]

private theorem decoded1213 : decodeKey 4 [16, 289, 305, 564, 564] = some code1213 := by
  rw [← serial1213]
  exact decodeKey_serial code1213 (by decide) (by decide +kernel)

private def code1214 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 0, 7].get⟩

private def adj1214 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 7], [1, 2], [2, 6, 13], [1, 6], [4, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1214 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1214 : Vector Nat 14 := #v[0, 31, 65, 32, 59, 13, 22, 38, 28, 18, 12, 16, 26, 36]

private theorem bfs1214 : bfsCheck 14 (adjData adj1214) (witnessData witness1214) = true := Eq.refl true

private theorem scores1214 : scoresCheck 14 2 (witnessData witness1214) scaled1214.toList = true := Eq.refl true

private theorem margin1214 : marginCheck 14 (adjData adj1214) scaled1214.toList = true := Eq.refl true

private def vertices1214 : Vector code1214.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1214.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1214.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1214.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1214.extra 4))⟩]

private def edges1214 : List (code1214.Vertex × code1214.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1214.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1214.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1214.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1214.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1214.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1214.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1214.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1214.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1214.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1214.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1214.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1214.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1214.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1214.extra 4))⟩, Sum.inl 3)]

private theorem increasing1214 : MostafaCompact.increasing (vertices1214.toList.map (vertexKey code1214)) = true := Eq.refl true

private theorem verticesChecked1214 : (letI := codeOrder code1214; vertexVector code1214.Vertex) = vertices1214 :=
  vertexVector_of_increasing code1214 vertices1214 increasing1214

private theorem edgesChecked1214 : ((orderedEdges code1214) == edges1214) = true := Eq.refl true

private theorem adjRaw1214 : ((predecessorsFrom code1214 vertices1214 edges1214).toList == adj1214.toList) = true := Eq.refl true

private theorem adjChecked1214 : (letI := codeOrder code1214; indexedPredecessors code1214.graph) = adj1214 := by
  rw [← predecessorsFrom_eq, verticesChecked1214, beq_iff_eq.mp edgesChecked1214]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1214)

private theorem serial1214 : serialCode code1214 = [16, 289, 306, 560, 567] := Eq.refl [16, 289, 306, 560, 567]

private theorem decoded1214 : decodeKey 4 [16, 289, 306, 560, 567] = some code1214 := by
  rw [← serial1214]
  exact decodeKey_serial code1214 (by decide) (by decide +kernel)

private def code1215 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 1, 6].get⟩

private def adj1215 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 8], [1, 2], [6, 7, 13], [1, 6], [4, 5], [2, 4], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1215 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1215 : Vector Nat 14 := #v[0, 35, 55, 29, 51, 20, 25, 24, 33, 23, 16, 15, 21, 31]

private theorem bfs1215 : bfsCheck 14 (adjData adj1215) (witnessData witness1215) = true := Eq.refl true

private theorem scores1215 : scoresCheck 14 2 (witnessData witness1215) scaled1215.toList = true := Eq.refl true

private theorem margin1215 : marginCheck 14 (adjData adj1215) scaled1215.toList = true := Eq.refl true

private def vertices1215 : Vector code1215.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1215.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1215.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1215.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1215.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1215.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1215.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1215.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1215.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1215.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1215.extra 4))⟩]

private def edges1215 : List (code1215.Vertex × code1215.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1215.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1215.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1215.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1215.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1215.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1215.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1215.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1215.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1215.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1215.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1215.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1215.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1215.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1215.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1215.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1215.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1215.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1215.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1215.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1215.extra 4))⟩, Sum.inl 3)]

private theorem increasing1215 : MostafaCompact.increasing (vertices1215.toList.map (vertexKey code1215)) = true := Eq.refl true

private theorem verticesChecked1215 : (letI := codeOrder code1215; vertexVector code1215.Vertex) = vertices1215 :=
  vertexVector_of_increasing code1215 vertices1215 increasing1215

private theorem edgesChecked1215 : ((orderedEdges code1215) == edges1215) = true := Eq.refl true

private theorem adjRaw1215 : ((predecessorsFrom code1215 vertices1215 edges1215).toList == adj1215.toList) = true := Eq.refl true

private theorem adjChecked1215 : (letI := codeOrder code1215; indexedPredecessors code1215.graph) = adj1215 := by
  rw [← predecessorsFrom_eq, verticesChecked1215, beq_iff_eq.mp edgesChecked1215]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1215)

private theorem serial1215 : serialCode code1215 = [16, 289, 306, 561, 566] := Eq.refl [16, 289, 306, 561, 566]

private theorem decoded1215 : decodeKey 4 [16, 289, 306, 561, 566] = some code1215 := by
  rw [← serial1215]
  exact decodeKey_serial code1215 (by decide) (by decide +kernel)

private def code1216 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 2, 5].get⟩

private def adj1216 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 8, 13], [1, 6], [4, 5], [2, 8], [4, 7], [2, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1216 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1216 : Vector Nat 14 := #v[0, 39, 51, 31, 47, 24, 27, 20, 19, 28, 20, 16, 18, 26]

private theorem bfs1216 : bfsCheck 14 (adjData adj1216) (witnessData witness1216) = true := Eq.refl true

private theorem scores1216 : scoresCheck 14 2 (witnessData witness1216) scaled1216.toList = true := Eq.refl true

private theorem margin1216 : marginCheck 14 (adjData adj1216) scaled1216.toList = true := Eq.refl true

private def vertices1216 : Vector code1216.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1216.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1216.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1216.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1216.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1216.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1216.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1216.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1216.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1216.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1216.extra 4))⟩]

private def edges1216 : List (code1216.Vertex × code1216.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1216.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1216.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1216.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1216.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1216.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1216.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1216.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1216.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1216.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1216.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1216.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1216.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1216.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1216.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1216.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1216.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1216.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1216.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1216.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1216.extra 4))⟩, Sum.inl 3)]

private theorem increasing1216 : MostafaCompact.increasing (vertices1216.toList.map (vertexKey code1216)) = true := Eq.refl true

private theorem verticesChecked1216 : (letI := codeOrder code1216; vertexVector code1216.Vertex) = vertices1216 :=
  vertexVector_of_increasing code1216 vertices1216 increasing1216

private theorem edgesChecked1216 : ((orderedEdges code1216) == edges1216) = true := Eq.refl true

private theorem adjRaw1216 : ((predecessorsFrom code1216 vertices1216 edges1216).toList == adj1216.toList) = true := Eq.refl true

private theorem adjChecked1216 : (letI := codeOrder code1216; indexedPredecessors code1216.graph) = adj1216 := by
  rw [← predecessorsFrom_eq, verticesChecked1216, beq_iff_eq.mp edgesChecked1216]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1216)

private theorem serial1216 : serialCode code1216 = [16, 289, 306, 562, 565] := Eq.refl [16, 289, 306, 562, 565]

private theorem decoded1216 : decodeKey 4 [16, 289, 306, 562, 565] = some code1216 := by
  rw [← serial1216]
  exact decodeKey_serial code1216 (by decide) (by decide +kernel)

private def code1217 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 2, 3, 4].get⟩

private def adj1217 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 7, 10], [1, 2], [6, 9, 13], [1, 6], [4, 5], [2, 8], [7, 9], [4, 8], [2, 11], [10, 12], [11, 13], [4, 12]]

private def witness1217 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1217 : Vector Nat 14 := #v[0, 41, 49, 32, 45, 26, 28, 20, 16, 18, 24, 18, 17, 22]

private theorem bfs1217 : bfsCheck 14 (adjData adj1217) (witnessData witness1217) = true := Eq.refl true

private theorem scores1217 : scoresCheck 14 2 (witnessData witness1217) scaled1217.toList = true := Eq.refl true

private theorem margin1217 : marginCheck 14 (adjData adj1217) scaled1217.toList = true := Eq.refl true

private def vertices1217 : Vector code1217.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1217.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1217.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1217.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1217.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1217.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1217.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1217.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1217.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1217.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1217.extra 4))⟩]

private def edges1217 : List (code1217.Vertex × code1217.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1217.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1217.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1217.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1217.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1217.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1217.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1217.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1217.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1217.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1217.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1217.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1217.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1217.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1217.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1217.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1217.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1217.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1217.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1217.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1217.extra 4))⟩, Sum.inl 3)]

private theorem increasing1217 : MostafaCompact.increasing (vertices1217.toList.map (vertexKey code1217)) = true := Eq.refl true

private theorem verticesChecked1217 : (letI := codeOrder code1217; vertexVector code1217.Vertex) = vertices1217 :=
  vertexVector_of_increasing code1217 vertices1217 increasing1217

private theorem edgesChecked1217 : ((orderedEdges code1217) == edges1217) = true := Eq.refl true

private theorem adjRaw1217 : ((predecessorsFrom code1217 vertices1217 edges1217).toList == adj1217.toList) = true := Eq.refl true

private theorem adjChecked1217 : (letI := codeOrder code1217; indexedPredecessors code1217.graph) = adj1217 := by
  rw [← predecessorsFrom_eq, verticesChecked1217, beq_iff_eq.mp edgesChecked1217]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1217)

private theorem serial1217 : serialCode code1217 = [16, 289, 306, 563, 564] := Eq.refl [16, 289, 306, 563, 564]

private theorem decoded1217 : decodeKey 4 [16, 289, 306, 563, 564] = some code1217 := by
  rw [← serial1217]
  exact decodeKey_serial code1217 (by decide) (by decide +kernel)

private def code1218 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 0, 6].get⟩

private def adj1218 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 8], [1, 2], [2, 7, 13], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1218 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (6, 1), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1218 : Vector Nat 14 := #v[0, 36, 69, 40, 60, 10, 14, 24, 34, 22, 12, 11, 20, 32]

private theorem bfs1218 : bfsCheck 14 (adjData adj1218) (witnessData witness1218) = true := Eq.refl true

private theorem scores1218 : scoresCheck 14 2 (witnessData witness1218) scaled1218.toList = true := Eq.refl true

private theorem margin1218 : marginCheck 14 (adjData adj1218) scaled1218.toList = true := Eq.refl true

private def vertices1218 : Vector code1218.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1218.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1218.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1218.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1218.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1218.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1218.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1218.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1218.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1218.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1218.extra 4))⟩]

private def edges1218 : List (code1218.Vertex × code1218.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1218.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1218.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1218.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1218.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1218.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1218.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1218.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1218.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1218.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1218.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1218.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1218.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1218.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1218.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1218.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1218.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1218.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1218.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1218.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1218.extra 4))⟩, Sum.inl 3)]

private theorem increasing1218 : MostafaCompact.increasing (vertices1218.toList.map (vertexKey code1218)) = true := Eq.refl true

private theorem verticesChecked1218 : (letI := codeOrder code1218; vertexVector code1218.Vertex) = vertices1218 :=
  vertexVector_of_increasing code1218 vertices1218 increasing1218

private theorem edgesChecked1218 : ((orderedEdges code1218) == edges1218) = true := Eq.refl true

private theorem adjRaw1218 : ((predecessorsFrom code1218 vertices1218 edges1218).toList == adj1218.toList) = true := Eq.refl true

private theorem adjChecked1218 : (letI := codeOrder code1218; indexedPredecessors code1218.graph) = adj1218 := by
  rw [← predecessorsFrom_eq, verticesChecked1218, beq_iff_eq.mp edgesChecked1218]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1218)

private theorem serial1218 : serialCode code1218 = [16, 289, 307, 560, 566] := Eq.refl [16, 289, 307, 560, 566]

private theorem decoded1218 : decodeKey 4 [16, 289, 307, 560, 566] = some code1218 := by
  rw [← serial1218]
  exact decodeKey_serial code1218 (by decide) (by decide +kernel)

private def code1219 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 1, 5].get⟩

private def adj1219 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 8, 9], [1, 2], [7, 8, 13], [1, 6], [5, 7], [4, 6], [2, 4], [2, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1219 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 3), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 3), (6, 3), (4, 2), (5, 2), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1219 : Vector Nat 14 := #v[0, 119, 177, 112, 153, 57, 61, 80, 84, 86, 55, 39, 47, 76]

private theorem bfs1219 : bfsCheck 14 (adjData adj1219) (witnessData witness1219) = true := Eq.refl true

private theorem scores1219 : scoresCheck 14 6 (witnessData witness1219) scaled1219.toList = true := Eq.refl true

private theorem margin1219 : marginCheck 14 (adjData adj1219) scaled1219.toList = true := Eq.refl true

private def vertices1219 : Vector code1219.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1219.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1219.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1219.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1219.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1219.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1219.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1219.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1219.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1219.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1219.extra 4))⟩]

private def edges1219 : List (code1219.Vertex × code1219.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1219.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1219.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1219.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1219.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1219.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1219.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1219.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1219.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1219.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1219.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1219.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1219.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1219.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1219.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1219.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1219.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1219.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1219.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1219.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1219.extra 4))⟩, Sum.inl 3)]

private theorem increasing1219 : MostafaCompact.increasing (vertices1219.toList.map (vertexKey code1219)) = true := Eq.refl true

private theorem verticesChecked1219 : (letI := codeOrder code1219; vertexVector code1219.Vertex) = vertices1219 :=
  vertexVector_of_increasing code1219 vertices1219 increasing1219

private theorem edgesChecked1219 : ((orderedEdges code1219) == edges1219) = true := Eq.refl true

private theorem adjRaw1219 : ((predecessorsFrom code1219 vertices1219 edges1219).toList == adj1219.toList) = true := Eq.refl true

private theorem adjChecked1219 : (letI := codeOrder code1219; indexedPredecessors code1219.graph) = adj1219 := by
  rw [← predecessorsFrom_eq, verticesChecked1219, beq_iff_eq.mp edgesChecked1219]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1219)

private theorem serial1219 : serialCode code1219 = [16, 289, 307, 561, 565] := Eq.refl [16, 289, 307, 561, 565]

private theorem decoded1219 : decodeKey 4 [16, 289, 307, 561, 565] = some code1219 := by
  rw [← serial1219]
  exact decodeKey_serial code1219 (by decide) (by decide +kernel)

private def code1220 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 2, 4].get⟩

private def adj1220 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 8, 10], [1, 2], [7, 9, 13], [1, 6], [5, 7], [4, 6], [2, 9], [4, 8], [2, 11], [10, 12], [11, 13], [4, 12]]

private def witness1220 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 2), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1220 : Vector Nat 14 := #v[0, 42, 52, 36, 44, 24, 24, 28, 21, 19, 24, 17, 15, 20]

private theorem bfs1220 : bfsCheck 14 (adjData adj1220) (witnessData witness1220) = true := Eq.refl true

private theorem scores1220 : scoresCheck 14 2 (witnessData witness1220) scaled1220.toList = true := Eq.refl true

private theorem margin1220 : marginCheck 14 (adjData adj1220) scaled1220.toList = true := Eq.refl true

private def vertices1220 : Vector code1220.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1220.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1220.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1220.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1220.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1220.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1220.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1220.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1220.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1220.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1220.extra 4))⟩]

private def edges1220 : List (code1220.Vertex × code1220.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1220.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1220.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1220.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1220.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1220.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1220.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1220.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1220.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1220.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1220.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1220.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1220.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1220.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1220.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1220.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1220.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1220.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1220.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1220.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1220.extra 4))⟩, Sum.inl 3)]

private theorem increasing1220 : MostafaCompact.increasing (vertices1220.toList.map (vertexKey code1220)) = true := Eq.refl true

private theorem verticesChecked1220 : (letI := codeOrder code1220; vertexVector code1220.Vertex) = vertices1220 :=
  vertexVector_of_increasing code1220 vertices1220 increasing1220

private theorem edgesChecked1220 : ((orderedEdges code1220) == edges1220) = true := Eq.refl true

private theorem adjRaw1220 : ((predecessorsFrom code1220 vertices1220 edges1220).toList == adj1220.toList) = true := Eq.refl true

private theorem adjChecked1220 : (letI := codeOrder code1220; indexedPredecessors code1220.graph) = adj1220 := by
  rw [← predecessorsFrom_eq, verticesChecked1220, beq_iff_eq.mp edgesChecked1220]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1220)

private theorem serial1220 : serialCode code1220 = [16, 289, 307, 562, 564] := Eq.refl [16, 289, 307, 562, 564]

private theorem decoded1220 : decodeKey 4 [16, 289, 307, 562, 564] = some code1220 := by
  rw [← serial1220]
  exact decodeKey_serial code1220 (by decide) (by decide +kernel)

private def code1221 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 3, 3, 3].get⟩

private def adj1221 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 8, 11], [1, 2], [7, 10, 13], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [4, 9], [2, 12], [11, 13], [4, 12]]

private def witness1221 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 3), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 3), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 3), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (5, 3), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1221 : Vector Nat 14 := #v[0, 130, 151, 110, 127, 76, 76, 86, 64, 52, 55, 64, 52, 55]

private theorem bfs1221 : bfsCheck 14 (adjData adj1221) (witnessData witness1221) = true := Eq.refl true

private theorem scores1221 : scoresCheck 14 6 (witnessData witness1221) scaled1221.toList = true := Eq.refl true

private theorem margin1221 : marginCheck 14 (adjData adj1221) scaled1221.toList = true := Eq.refl true

private def vertices1221 : Vector code1221.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1221.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1221.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1221.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1221.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1221.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1221.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1221.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1221.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1221.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1221.extra 4))⟩]

private def edges1221 : List (code1221.Vertex × code1221.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1221.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1221.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1221.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1221.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1221.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1221.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1221.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1221.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1221.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1221.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1221.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1221.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1221.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1221.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1221.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1221.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1221.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1221.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1221.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1221.extra 4))⟩, Sum.inl 3)]

private theorem increasing1221 : MostafaCompact.increasing (vertices1221.toList.map (vertexKey code1221)) = true := Eq.refl true

private theorem verticesChecked1221 : (letI := codeOrder code1221; vertexVector code1221.Vertex) = vertices1221 :=
  vertexVector_of_increasing code1221 vertices1221 increasing1221

private theorem edgesChecked1221 : ((orderedEdges code1221) == edges1221) = true := Eq.refl true

private theorem adjRaw1221 : ((predecessorsFrom code1221 vertices1221 edges1221).toList == adj1221.toList) = true := Eq.refl true

private theorem adjChecked1221 : (letI := codeOrder code1221; indexedPredecessors code1221.graph) = adj1221 := by
  rw [← predecessorsFrom_eq, verticesChecked1221, beq_iff_eq.mp edgesChecked1221]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1221)

private theorem serial1221 : serialCode code1221 = [16, 289, 307, 563, 563] := Eq.refl [16, 289, 307, 563, 563]

private theorem decoded1221 : decodeKey 4 [16, 289, 307, 563, 563] = some code1221 := by
  rw [← serial1221]
  exact decodeKey_serial code1221 (by decide) (by decide +kernel)

private def code1222 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 0, 5].get⟩

private def adj1222 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 9], [1, 2], [2, 8, 13], [1, 6], [5, 7], [6, 8], [4, 7], [2, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1222 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1222 : Vector Nat 14 := #v[0, 43, 68, 44, 60, 16, 14, 20, 29, 28, 14, 6, 12, 26]

private theorem bfs1222 : bfsCheck 14 (adjData adj1222) (witnessData witness1222) = true := Eq.refl true

private theorem scores1222 : scoresCheck 14 2 (witnessData witness1222) scaled1222.toList = true := Eq.refl true

private theorem margin1222 : marginCheck 14 (adjData adj1222) scaled1222.toList = true := Eq.refl true

private def vertices1222 : Vector code1222.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1222.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1222.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1222.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1222.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1222.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1222.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1222.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1222.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1222.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1222.extra 4))⟩]

private def edges1222 : List (code1222.Vertex × code1222.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1222.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1222.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1222.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1222.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1222.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1222.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1222.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1222.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1222.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1222.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1222.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1222.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1222.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1222.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1222.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1222.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1222.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1222.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1222.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1222.extra 4))⟩, Sum.inl 3)]

private theorem increasing1222 : MostafaCompact.increasing (vertices1222.toList.map (vertexKey code1222)) = true := Eq.refl true

private theorem verticesChecked1222 : (letI := codeOrder code1222; vertexVector code1222.Vertex) = vertices1222 :=
  vertexVector_of_increasing code1222 vertices1222 increasing1222

private theorem edgesChecked1222 : ((orderedEdges code1222) == edges1222) = true := Eq.refl true

private theorem adjRaw1222 : ((predecessorsFrom code1222 vertices1222 edges1222).toList == adj1222.toList) = true := Eq.refl true

private theorem adjChecked1222 : (letI := codeOrder code1222; indexedPredecessors code1222.graph) = adj1222 := by
  rw [← predecessorsFrom_eq, verticesChecked1222, beq_iff_eq.mp edgesChecked1222]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1222)

private theorem serial1222 : serialCode code1222 = [16, 289, 308, 560, 565] := Eq.refl [16, 289, 308, 560, 565]

private theorem decoded1222 : decodeKey 4 [16, 289, 308, 560, 565] = some code1222 := by
  rw [← serial1222]
  exact decodeKey_serial code1222 (by decide) (by decide +kernel)

private def code1223 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 1, 4].get⟩

private def adj1223 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 9, 10], [1, 2], [8, 9, 13], [1, 6], [5, 7], [6, 8], [4, 7], [2, 4], [2, 11], [10, 12], [11, 13], [4, 12]]

private def witness1223 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1223 : Vector Nat 14 := #v[0, 44, 58, 42, 48, 21, 19, 22, 28, 28, 22, 13, 11, 18]

private theorem bfs1223 : bfsCheck 14 (adjData adj1223) (witnessData witness1223) = true := Eq.refl true

private theorem scores1223 : scoresCheck 14 2 (witnessData witness1223) scaled1223.toList = true := Eq.refl true

private theorem margin1223 : marginCheck 14 (adjData adj1223) scaled1223.toList = true := Eq.refl true

private def vertices1223 : Vector code1223.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1223.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1223.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1223.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1223.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1223.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1223.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1223.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1223.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1223.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1223.extra 4))⟩]

private def edges1223 : List (code1223.Vertex × code1223.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1223.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1223.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1223.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1223.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1223.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1223.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1223.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1223.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1223.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1223.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1223.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1223.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1223.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1223.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1223.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1223.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1223.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1223.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1223.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1223.extra 4))⟩, Sum.inl 3)]

private theorem increasing1223 : MostafaCompact.increasing (vertices1223.toList.map (vertexKey code1223)) = true := Eq.refl true

private theorem verticesChecked1223 : (letI := codeOrder code1223; vertexVector code1223.Vertex) = vertices1223 :=
  vertexVector_of_increasing code1223 vertices1223 increasing1223

private theorem edgesChecked1223 : ((orderedEdges code1223) == edges1223) = true := Eq.refl true

private theorem adjRaw1223 : ((predecessorsFrom code1223 vertices1223 edges1223).toList == adj1223.toList) = true := Eq.refl true

private theorem adjChecked1223 : (letI := codeOrder code1223; indexedPredecessors code1223.graph) = adj1223 := by
  rw [← predecessorsFrom_eq, verticesChecked1223, beq_iff_eq.mp edgesChecked1223]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1223)

private theorem serial1223 : serialCode code1223 = [16, 289, 308, 561, 564] := Eq.refl [16, 289, 308, 561, 564]

private theorem decoded1223 : decodeKey 4 [16, 289, 308, 561, 564] = some code1223 := by
  rw [← serial1223]
  exact decodeKey_serial code1223 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1212).take 12 = [[16, 289, 305, 563, 565], [16, 289, 305, 564, 564], [16, 289, 306, 560, 567], [16, 289, 306, 561, 566], [16, 289, 306, 562, 565], [16, 289, 306, 563, 564], [16, 289, 307, 560, 566], [16, 289, 307, 561, 565], [16, 289, 307, 562, 564], [16, 289, 307, 563, 563], [16, 289, 308, 560, 565], [16, 289, 308, 561, 564]] :=
  Eq.refl [[16, 289, 305, 563, 565], [16, 289, 305, 564, 564], [16, 289, 306, 560, 567], [16, 289, 306, 561, 566], [16, 289, 306, 562, 565], [16, 289, 306, 563, 564], [16, 289, 307, 560, 566], [16, 289, 307, 561, 565], [16, 289, 307, 562, 564], [16, 289, 307, 563, 563], [16, 289, 308, 560, 565], [16, 289, 308, 561, 564]]

theorem slice1212 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1212 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1212 (MostafaFinal.strict_of_compact code1212 adj1212 witness1212
    scaled1212 6 adjChecked1212.symm bfs1212 scores1212 margin1212)
  (scoresOn_cons decoded1213 (MostafaFinal.strict_of_compact code1213 adj1213 witness1213
    scaled1213 2 adjChecked1213.symm bfs1213 scores1213 margin1213)
  (scoresOn_cons decoded1214 (MostafaFinal.strict_of_compact code1214 adj1214 witness1214
    scaled1214 2 adjChecked1214.symm bfs1214 scores1214 margin1214)
  (scoresOn_cons decoded1215 (MostafaFinal.strict_of_compact code1215 adj1215 witness1215
    scaled1215 2 adjChecked1215.symm bfs1215 scores1215 margin1215)
  (scoresOn_cons decoded1216 (MostafaFinal.strict_of_compact code1216 adj1216 witness1216
    scaled1216 2 adjChecked1216.symm bfs1216 scores1216 margin1216)
  (scoresOn_cons decoded1217 (MostafaFinal.strict_of_compact code1217 adj1217 witness1217
    scaled1217 2 adjChecked1217.symm bfs1217 scores1217 margin1217)
  (scoresOn_cons decoded1218 (MostafaFinal.strict_of_compact code1218 adj1218 witness1218
    scaled1218 2 adjChecked1218.symm bfs1218 scores1218 margin1218)
  (scoresOn_cons decoded1219 (MostafaFinal.strict_of_compact code1219 adj1219 witness1219
    scaled1219 6 adjChecked1219.symm bfs1219 scores1219 margin1219)
  (scoresOn_cons decoded1220 (MostafaFinal.strict_of_compact code1220 adj1220 witness1220
    scaled1220 2 adjChecked1220.symm bfs1220 scores1220 margin1220)
  (scoresOn_cons decoded1221 (MostafaFinal.strict_of_compact code1221 adj1221 witness1221
    scaled1221 6 adjChecked1221.symm bfs1221 scores1221 margin1221)
  (scoresOn_cons decoded1222 (MostafaFinal.strict_of_compact code1222 adj1222 witness1222
    scaled1222 2 adjChecked1222.symm bfs1222 scores1222 margin1222)
  (scoresOn_cons decoded1223 (MostafaFinal.strict_of_compact code1223 adj1223 witness1223
    scaled1223 2 adjChecked1223.symm bfs1223 scores1223 margin1223)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1212N12
