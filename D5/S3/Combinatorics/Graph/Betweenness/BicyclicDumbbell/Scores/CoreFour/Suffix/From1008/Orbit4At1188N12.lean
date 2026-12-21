/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1188N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1188 through 1199. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1188N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1188 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 2, 6].get⟩

private def adj1188 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 7, 13], [1, 5], [3, 4], [2, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1188 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1188 : Vector Nat 14 := #v[0, 40, 52, 44, 22, 22, 20, 18, 34, 26, 20, 18, 22, 30]

private theorem bfs1188 : bfsCheck 14 (adjData adj1188) (witnessData witness1188) = true := Eq.refl true

private theorem scores1188 : scoresCheck 14 2 (witnessData witness1188) scaled1188.toList = true := Eq.refl true

private theorem margin1188 : marginCheck 14 (adjData adj1188) scaled1188.toList = true := Eq.refl true

private def vertices1188 : Vector code1188.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1188.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1188.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1188.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1188.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1188.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1188.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1188.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1188.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1188.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1188.extra 4))⟩]

private def edges1188 : List (code1188.Vertex × code1188.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1188.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1188.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1188.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1188.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1188.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1188.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1188.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1188.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1188.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1188.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1188.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1188.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1188.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1188.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1188.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1188.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1188.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1188.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1188.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1188.extra 4))⟩, Sum.inl 3)]

private theorem increasing1188 : MostafaCompact.increasing (vertices1188.toList.map (vertexKey code1188)) = true := Eq.refl true

private theorem verticesChecked1188 : (letI := codeOrder code1188; vertexVector code1188.Vertex) = vertices1188 :=
  vertexVector_of_increasing code1188 vertices1188 increasing1188

private theorem edgesChecked1188 : ((orderedEdges code1188) == edges1188) = true := Eq.refl true

private theorem adjRaw1188 : ((predecessorsFrom code1188 vertices1188 edges1188).toList == adj1188.toList) = true := Eq.refl true

private theorem adjChecked1188 : (letI := codeOrder code1188; indexedPredecessors code1188.graph) = adj1188 := by
  rw [← predecessorsFrom_eq, verticesChecked1188, beq_iff_eq.mp edgesChecked1188]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1188)

private theorem serial1188 : serialCode code1188 = [16, 288, 306, 562, 566] := Eq.refl [16, 288, 306, 562, 566]

private theorem decoded1188 : decodeKey 4 [16, 288, 306, 562, 566] = some code1188 := by
  rw [← serial1188]
  exact decodeKey_serial code1188 (by decide) (by decide +kernel)

private def code1189 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 3, 5].get⟩

private def adj1189 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 9], [5, 8, 13], [1, 5], [3, 4], [2, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1189 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 3), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 3), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1189 : Vector Nat 14 := #v[0, 127, 157, 133, 73, 73, 64, 52, 55, 89, 67, 55, 58, 77]

private theorem bfs1189 : bfsCheck 14 (adjData adj1189) (witnessData witness1189) = true := Eq.refl true

private theorem scores1189 : scoresCheck 14 6 (witnessData witness1189) scaled1189.toList = true := Eq.refl true

private theorem margin1189 : marginCheck 14 (adjData adj1189) scaled1189.toList = true := Eq.refl true

private def vertices1189 : Vector code1189.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1189.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1189.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1189.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1189.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1189.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1189.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1189.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1189.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1189.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1189.extra 4))⟩]

private def edges1189 : List (code1189.Vertex × code1189.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1189.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1189.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1189.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1189.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1189.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1189.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1189.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1189.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1189.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1189.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1189.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1189.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1189.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1189.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1189.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1189.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1189.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1189.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1189.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1189.extra 4))⟩, Sum.inl 3)]

private theorem increasing1189 : MostafaCompact.increasing (vertices1189.toList.map (vertexKey code1189)) = true := Eq.refl true

private theorem verticesChecked1189 : (letI := codeOrder code1189; vertexVector code1189.Vertex) = vertices1189 :=
  vertexVector_of_increasing code1189 vertices1189 increasing1189

private theorem edgesChecked1189 : ((orderedEdges code1189) == edges1189) = true := Eq.refl true

private theorem adjRaw1189 : ((predecessorsFrom code1189 vertices1189 edges1189).toList == adj1189.toList) = true := Eq.refl true

private theorem adjChecked1189 : (letI := codeOrder code1189; indexedPredecessors code1189.graph) = adj1189 := by
  rw [← predecessorsFrom_eq, verticesChecked1189, beq_iff_eq.mp edgesChecked1189]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1189)

private theorem serial1189 : serialCode code1189 = [16, 288, 306, 563, 565] := Eq.refl [16, 288, 306, 563, 565]

private theorem decoded1189 : decodeKey 4 [16, 288, 306, 563, 565] = some code1189 := by
  rw [← serial1189]
  exact decodeKey_serial code1189 (by decide) (by decide +kernel)

private def code1190 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 4, 4].get⟩

private def adj1190 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 10], [5, 9, 13], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [3, 8], [2, 11], [10, 12], [11, 13], [3, 12]]

private def witness1190 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1190 : Vector Nat 14 := #v[0, 42, 52, 44, 24, 24, 25, 19, 17, 21, 25, 19, 17, 21]

private theorem bfs1190 : bfsCheck 14 (adjData adj1190) (witnessData witness1190) = true := Eq.refl true

private theorem scores1190 : scoresCheck 14 2 (witnessData witness1190) scaled1190.toList = true := Eq.refl true

private theorem margin1190 : marginCheck 14 (adjData adj1190) scaled1190.toList = true := Eq.refl true

private def vertices1190 : Vector code1190.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1190.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1190.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1190.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1190.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1190.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1190.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1190.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1190.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1190.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1190.extra 4))⟩]

private def edges1190 : List (code1190.Vertex × code1190.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1190.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1190.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1190.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1190.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1190.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1190.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1190.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1190.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1190.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1190.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1190.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1190.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1190.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1190.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1190.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1190.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1190.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1190.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1190.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1190.extra 4))⟩, Sum.inl 3)]

private theorem increasing1190 : MostafaCompact.increasing (vertices1190.toList.map (vertexKey code1190)) = true := Eq.refl true

private theorem verticesChecked1190 : (letI := codeOrder code1190; vertexVector code1190.Vertex) = vertices1190 :=
  vertexVector_of_increasing code1190 vertices1190 increasing1190

private theorem edgesChecked1190 : ((orderedEdges code1190) == edges1190) = true := Eq.refl true

private theorem adjRaw1190 : ((predecessorsFrom code1190 vertices1190 edges1190).toList == adj1190.toList) = true := Eq.refl true

private theorem adjChecked1190 : (letI := codeOrder code1190; indexedPredecessors code1190.graph) = adj1190 := by
  rw [← predecessorsFrom_eq, verticesChecked1190, beq_iff_eq.mp edgesChecked1190]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1190)

private theorem serial1190 : serialCode code1190 = [16, 288, 306, 564, 564] := Eq.refl [16, 288, 306, 564, 564]

private theorem decoded1190 : decodeKey 4 [16, 288, 306, 564, 564] = some code1190 := by
  rw [← serial1190]
  exact decodeKey_serial code1190 (by decide) (by decide +kernel)

private def code1191 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 0, 7].get⟩

private def adj1191 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 6, 13], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1191 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (6, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1191 : Vector Nat 14 := #v[0, 42, 70, 60, 10, 8, 18, 38, 28, 18, 12, 16, 26, 36]

private theorem bfs1191 : bfsCheck 14 (adjData adj1191) (witnessData witness1191) = true := Eq.refl true

private theorem scores1191 : scoresCheck 14 2 (witnessData witness1191) scaled1191.toList = true := Eq.refl true

private theorem margin1191 : marginCheck 14 (adjData adj1191) scaled1191.toList = true := Eq.refl true

private def vertices1191 : Vector code1191.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1191.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1191.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1191.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1191.extra 4))⟩]

private def edges1191 : List (code1191.Vertex × code1191.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1191.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1191.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1191.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1191.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1191.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1191.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1191.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1191.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1191.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1191.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1191.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1191.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1191.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1191.extra 4))⟩, Sum.inl 3)]

private theorem increasing1191 : MostafaCompact.increasing (vertices1191.toList.map (vertexKey code1191)) = true := Eq.refl true

private theorem verticesChecked1191 : (letI := codeOrder code1191; vertexVector code1191.Vertex) = vertices1191 :=
  vertexVector_of_increasing code1191 vertices1191 increasing1191

private theorem edgesChecked1191 : ((orderedEdges code1191) == edges1191) = true := Eq.refl true

private theorem adjRaw1191 : ((predecessorsFrom code1191 vertices1191 edges1191).toList == adj1191.toList) = true := Eq.refl true

private theorem adjChecked1191 : (letI := codeOrder code1191; indexedPredecessors code1191.graph) = adj1191 := by
  rw [← predecessorsFrom_eq, verticesChecked1191, beq_iff_eq.mp edgesChecked1191]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1191)

private theorem serial1191 : serialCode code1191 = [16, 288, 307, 560, 567] := Eq.refl [16, 288, 307, 560, 567]

private theorem decoded1191 : decodeKey 4 [16, 288, 307, 560, 567] = some code1191 := by
  rw [← serial1191]
  exact decodeKey_serial code1191 (by decide) (by decide +kernel)

private def code1192 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 1, 6].get⟩

private def adj1192 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 8], [6, 7, 13], [1, 5], [4, 6], [3, 5], [2, 3], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1192 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1192 : Vector Nat 14 := #v[0, 42, 62, 50, 15, 13, 18, 30, 34, 24, 17, 15, 20, 30]

private theorem bfs1192 : bfsCheck 14 (adjData adj1192) (witnessData witness1192) = true := Eq.refl true

private theorem scores1192 : scoresCheck 14 2 (witnessData witness1192) scaled1192.toList = true := Eq.refl true

private theorem margin1192 : marginCheck 14 (adjData adj1192) scaled1192.toList = true := Eq.refl true

private def vertices1192 : Vector code1192.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1192.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1192.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1192.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1192.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1192.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1192.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1192.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1192.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1192.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1192.extra 4))⟩]

private def edges1192 : List (code1192.Vertex × code1192.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1192.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1192.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1192.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1192.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1192.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1192.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1192.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1192.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1192.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1192.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1192.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1192.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1192.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1192.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1192.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1192.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1192.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1192.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1192.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1192.extra 4))⟩, Sum.inl 3)]

private theorem increasing1192 : MostafaCompact.increasing (vertices1192.toList.map (vertexKey code1192)) = true := Eq.refl true

private theorem verticesChecked1192 : (letI := codeOrder code1192; vertexVector code1192.Vertex) = vertices1192 :=
  vertexVector_of_increasing code1192 vertices1192 increasing1192

private theorem edgesChecked1192 : ((orderedEdges code1192) == edges1192) = true := Eq.refl true

private theorem adjRaw1192 : ((predecessorsFrom code1192 vertices1192 edges1192).toList == adj1192.toList) = true := Eq.refl true

private theorem adjChecked1192 : (letI := codeOrder code1192; indexedPredecessors code1192.graph) = adj1192 := by
  rw [← predecessorsFrom_eq, verticesChecked1192, beq_iff_eq.mp edgesChecked1192]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1192)

private theorem serial1192 : serialCode code1192 = [16, 288, 307, 561, 566] := Eq.refl [16, 288, 307, 561, 566]

private theorem decoded1192 : decodeKey 4 [16, 288, 307, 561, 566] = some code1192 := by
  rw [← serial1192]
  exact decodeKey_serial code1192 (by decide) (by decide +kernel)

private def code1193 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 2, 5].get⟩

private def adj1193 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 8, 13], [1, 5], [4, 6], [3, 5], [2, 8], [3, 7], [2, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1193 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1193 : Vector Nat 14 := #v[0, 44, 56, 44, 21, 19, 22, 23, 21, 30, 22, 18, 18, 24]

private theorem bfs1193 : bfsCheck 14 (adjData adj1193) (witnessData witness1193) = true := Eq.refl true

private theorem scores1193 : scoresCheck 14 2 (witnessData witness1193) scaled1193.toList = true := Eq.refl true

private theorem margin1193 : marginCheck 14 (adjData adj1193) scaled1193.toList = true := Eq.refl true

private def vertices1193 : Vector code1193.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1193.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1193.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1193.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1193.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1193.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1193.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1193.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1193.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1193.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1193.extra 4))⟩]

private def edges1193 : List (code1193.Vertex × code1193.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1193.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1193.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1193.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1193.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1193.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1193.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1193.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1193.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1193.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1193.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1193.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1193.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1193.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1193.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1193.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1193.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1193.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1193.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1193.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1193.extra 4))⟩, Sum.inl 3)]

private theorem increasing1193 : MostafaCompact.increasing (vertices1193.toList.map (vertexKey code1193)) = true := Eq.refl true

private theorem verticesChecked1193 : (letI := codeOrder code1193; vertexVector code1193.Vertex) = vertices1193 :=
  vertexVector_of_increasing code1193 vertices1193 increasing1193

private theorem edgesChecked1193 : ((orderedEdges code1193) == edges1193) = true := Eq.refl true

private theorem adjRaw1193 : ((predecessorsFrom code1193 vertices1193 edges1193).toList == adj1193.toList) = true := Eq.refl true

private theorem adjChecked1193 : (letI := codeOrder code1193; indexedPredecessors code1193.graph) = adj1193 := by
  rw [← predecessorsFrom_eq, verticesChecked1193, beq_iff_eq.mp edgesChecked1193]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1193)

private theorem serial1193 : serialCode code1193 = [16, 288, 307, 562, 565] := Eq.refl [16, 288, 307, 562, 565]

private theorem decoded1193 : decodeKey 4 [16, 288, 307, 562, 565] = some code1193 := by
  rw [← serial1193]
  exact decodeKey_serial code1193 (by decide) (by decide +kernel)

private def code1194 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 3, 4].get⟩

private def adj1194 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 7, 10], [6, 9, 13], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [3, 8], [2, 11], [10, 12], [11, 13], [3, 12]]

private def witness1194 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1194 : Vector Nat 14 := #v[0, 45, 53, 41, 24, 22, 24, 22, 18, 18, 26, 20, 18, 21]

private theorem bfs1194 : bfsCheck 14 (adjData adj1194) (witnessData witness1194) = true := Eq.refl true

private theorem scores1194 : scoresCheck 14 2 (witnessData witness1194) scaled1194.toList = true := Eq.refl true

private theorem margin1194 : marginCheck 14 (adjData adj1194) scaled1194.toList = true := Eq.refl true

private def vertices1194 : Vector code1194.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1194.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1194.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1194.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1194.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1194.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1194.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1194.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1194.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1194.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1194.extra 4))⟩]

private def edges1194 : List (code1194.Vertex × code1194.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1194.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1194.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1194.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1194.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1194.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1194.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1194.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1194.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1194.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1194.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1194.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1194.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1194.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1194.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1194.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1194.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1194.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1194.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1194.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1194.extra 4))⟩, Sum.inl 3)]

private theorem increasing1194 : MostafaCompact.increasing (vertices1194.toList.map (vertexKey code1194)) = true := Eq.refl true

private theorem verticesChecked1194 : (letI := codeOrder code1194; vertexVector code1194.Vertex) = vertices1194 :=
  vertexVector_of_increasing code1194 vertices1194 increasing1194

private theorem edgesChecked1194 : ((orderedEdges code1194) == edges1194) = true := Eq.refl true

private theorem adjRaw1194 : ((predecessorsFrom code1194 vertices1194 edges1194).toList == adj1194.toList) = true := Eq.refl true

private theorem adjChecked1194 : (letI := codeOrder code1194; indexedPredecessors code1194.graph) = adj1194 := by
  rw [← predecessorsFrom_eq, verticesChecked1194, beq_iff_eq.mp edgesChecked1194]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1194)

private theorem serial1194 : serialCode code1194 = [16, 288, 307, 563, 564] := Eq.refl [16, 288, 307, 563, 564]

private theorem decoded1194 : decodeKey 4 [16, 288, 307, 563, 564] = some code1194 := by
  rw [← serial1194]
  exact decodeKey_serial code1194 (by decide) (by decide +kernel)

private def code1195 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 0, 6].get⟩

private def adj1195 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 7, 13], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1195 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1195 : Vector Nat 14 := #v[0, 48, 71, 62, 16, 8, 12, 24, 34, 22, 12, 11, 20, 32]

private theorem bfs1195 : bfsCheck 14 (adjData adj1195) (witnessData witness1195) = true := Eq.refl true

private theorem scores1195 : scoresCheck 14 2 (witnessData witness1195) scaled1195.toList = true := Eq.refl true

private theorem margin1195 : marginCheck 14 (adjData adj1195) scaled1195.toList = true := Eq.refl true

private def vertices1195 : Vector code1195.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1195.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1195.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1195.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1195.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1195.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1195.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1195.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1195.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1195.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1195.extra 4))⟩]

private def edges1195 : List (code1195.Vertex × code1195.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1195.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1195.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1195.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1195.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1195.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1195.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1195.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1195.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1195.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1195.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1195.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1195.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1195.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1195.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1195.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1195.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1195.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1195.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1195.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1195.extra 4))⟩, Sum.inl 3)]

private theorem increasing1195 : MostafaCompact.increasing (vertices1195.toList.map (vertexKey code1195)) = true := Eq.refl true

private theorem verticesChecked1195 : (letI := codeOrder code1195; vertexVector code1195.Vertex) = vertices1195 :=
  vertexVector_of_increasing code1195 vertices1195 increasing1195

private theorem edgesChecked1195 : ((orderedEdges code1195) == edges1195) = true := Eq.refl true

private theorem adjRaw1195 : ((predecessorsFrom code1195 vertices1195 edges1195).toList == adj1195.toList) = true := Eq.refl true

private theorem adjChecked1195 : (letI := codeOrder code1195; indexedPredecessors code1195.graph) = adj1195 := by
  rw [← predecessorsFrom_eq, verticesChecked1195, beq_iff_eq.mp edgesChecked1195]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1195)

private theorem serial1195 : serialCode code1195 = [16, 288, 308, 560, 566] := Eq.refl [16, 288, 308, 560, 566]

private theorem decoded1195 : decodeKey 4 [16, 288, 308, 560, 566] = some code1195 := by
  rw [← serial1195]
  exact decodeKey_serial code1195 (by decide) (by decide +kernel)

private def code1196 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 1, 5].get⟩

private def adj1196 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 9], [7, 8, 13], [1, 5], [4, 6], [5, 7], [3, 6], [2, 3], [2, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1196 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 3), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (6, 3), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1196 : Vector Nat 14 := #v[0, 144, 188, 155, 62, 46, 50, 72, 94, 87, 56, 40, 47, 75]

private theorem bfs1196 : bfsCheck 14 (adjData adj1196) (witnessData witness1196) = true := Eq.refl true

private theorem scores1196 : scoresCheck 14 6 (witnessData witness1196) scaled1196.toList = true := Eq.refl true

private theorem margin1196 : marginCheck 14 (adjData adj1196) scaled1196.toList = true := Eq.refl true

private def vertices1196 : Vector code1196.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1196.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1196.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1196.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1196.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1196.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1196.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1196.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1196.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1196.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1196.extra 4))⟩]

private def edges1196 : List (code1196.Vertex × code1196.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1196.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1196.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1196.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1196.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1196.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1196.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1196.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1196.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1196.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1196.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1196.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1196.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1196.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1196.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1196.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1196.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1196.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1196.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1196.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1196.extra 4))⟩, Sum.inl 3)]

private theorem increasing1196 : MostafaCompact.increasing (vertices1196.toList.map (vertexKey code1196)) = true := Eq.refl true

private theorem verticesChecked1196 : (letI := codeOrder code1196; vertexVector code1196.Vertex) = vertices1196 :=
  vertexVector_of_increasing code1196 vertices1196 increasing1196

private theorem edgesChecked1196 : ((orderedEdges code1196) == edges1196) = true := Eq.refl true

private theorem adjRaw1196 : ((predecessorsFrom code1196 vertices1196 edges1196).toList == adj1196.toList) = true := Eq.refl true

private theorem adjChecked1196 : (letI := codeOrder code1196; indexedPredecessors code1196.graph) = adj1196 := by
  rw [← predecessorsFrom_eq, verticesChecked1196, beq_iff_eq.mp edgesChecked1196]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1196)

private theorem serial1196 : serialCode code1196 = [16, 288, 308, 561, 565] := Eq.refl [16, 288, 308, 561, 565]

private theorem decoded1196 : decodeKey 4 [16, 288, 308, 561, 565] = some code1196 := by
  rw [← serial1196]
  exact decodeKey_serial code1196 (by decide) (by decide +kernel)

private def code1197 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 2, 4].get⟩

private def adj1197 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 10], [7, 9, 13], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [3, 8], [2, 11], [10, 12], [11, 13], [3, 12]]

private def witness1197 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1197 : Vector Nat 14 := #v[0, 48, 56, 43, 24, 20, 20, 24, 24, 22, 25, 18, 16, 20]

private theorem bfs1197 : bfsCheck 14 (adjData adj1197) (witnessData witness1197) = true := Eq.refl true

private theorem scores1197 : scoresCheck 14 2 (witnessData witness1197) scaled1197.toList = true := Eq.refl true

private theorem margin1197 : marginCheck 14 (adjData adj1197) scaled1197.toList = true := Eq.refl true

private def vertices1197 : Vector code1197.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1197.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1197.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1197.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1197.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1197.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1197.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1197.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1197.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1197.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1197.extra 4))⟩]

private def edges1197 : List (code1197.Vertex × code1197.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1197.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1197.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1197.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1197.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1197.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1197.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1197.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1197.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1197.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1197.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1197.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1197.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1197.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1197.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1197.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1197.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1197.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1197.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1197.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1197.extra 4))⟩, Sum.inl 3)]

private theorem increasing1197 : MostafaCompact.increasing (vertices1197.toList.map (vertexKey code1197)) = true := Eq.refl true

private theorem verticesChecked1197 : (letI := codeOrder code1197; vertexVector code1197.Vertex) = vertices1197 :=
  vertexVector_of_increasing code1197 vertices1197 increasing1197

private theorem edgesChecked1197 : ((orderedEdges code1197) == edges1197) = true := Eq.refl true

private theorem adjRaw1197 : ((predecessorsFrom code1197 vertices1197 edges1197).toList == adj1197.toList) = true := Eq.refl true

private theorem adjChecked1197 : (letI := codeOrder code1197; indexedPredecessors code1197.graph) = adj1197 := by
  rw [← predecessorsFrom_eq, verticesChecked1197, beq_iff_eq.mp edgesChecked1197]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1197)

private theorem serial1197 : serialCode code1197 = [16, 288, 308, 562, 564] := Eq.refl [16, 288, 308, 562, 564]

private theorem decoded1197 : decodeKey 4 [16, 288, 308, 562, 564] = some code1197 := by
  rw [← serial1197]
  exact decodeKey_serial code1197 (by decide) (by decide +kernel)

private def code1198 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 3, 3].get⟩

private def adj1198 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 8, 11], [7, 10, 13], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [3, 9], [2, 12], [11, 13], [3, 12]]

private def witness1198 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 3), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 3), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 3), (5, 3), (4, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 3), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1198 : Vector Nat 14 := #v[0, 146, 161, 121, 78, 66, 66, 76, 69, 57, 57, 69, 57, 57]

private theorem bfs1198 : bfsCheck 14 (adjData adj1198) (witnessData witness1198) = true := Eq.refl true

private theorem scores1198 : scoresCheck 14 6 (witnessData witness1198) scaled1198.toList = true := Eq.refl true

private theorem margin1198 : marginCheck 14 (adjData adj1198) scaled1198.toList = true := Eq.refl true

private def vertices1198 : Vector code1198.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1198.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1198.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1198.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1198.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1198.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1198.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1198.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1198.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1198.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1198.extra 4))⟩]

private def edges1198 : List (code1198.Vertex × code1198.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1198.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1198.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1198.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1198.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1198.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1198.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1198.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1198.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1198.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1198.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1198.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1198.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1198.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1198.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1198.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1198.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1198.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1198.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1198.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1198.extra 4))⟩, Sum.inl 3)]

private theorem increasing1198 : MostafaCompact.increasing (vertices1198.toList.map (vertexKey code1198)) = true := Eq.refl true

private theorem verticesChecked1198 : (letI := codeOrder code1198; vertexVector code1198.Vertex) = vertices1198 :=
  vertexVector_of_increasing code1198 vertices1198 increasing1198

private theorem edgesChecked1198 : ((orderedEdges code1198) == edges1198) = true := Eq.refl true

private theorem adjRaw1198 : ((predecessorsFrom code1198 vertices1198 edges1198).toList == adj1198.toList) = true := Eq.refl true

private theorem adjChecked1198 : (letI := codeOrder code1198; indexedPredecessors code1198.graph) = adj1198 := by
  rw [← predecessorsFrom_eq, verticesChecked1198, beq_iff_eq.mp edgesChecked1198]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1198)

private theorem serial1198 : serialCode code1198 = [16, 288, 308, 563, 563] := Eq.refl [16, 288, 308, 563, 563]

private theorem decoded1198 : decodeKey 4 [16, 288, 308, 563, 563] = some code1198 := by
  rw [← serial1198]
  exact decodeKey_serial code1198 (by decide) (by decide +kernel)

private def code1199 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 0, 5].get⟩

private def adj1199 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 8, 13], [1, 5], [4, 6], [5, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1199 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1199 : Vector Nat 14 := #v[0, 53, 70, 62, 24, 14, 12, 19, 30, 28, 14, 6, 12, 26]

private theorem bfs1199 : bfsCheck 14 (adjData adj1199) (witnessData witness1199) = true := Eq.refl true

private theorem scores1199 : scoresCheck 14 2 (witnessData witness1199) scaled1199.toList = true := Eq.refl true

private theorem margin1199 : marginCheck 14 (adjData adj1199) scaled1199.toList = true := Eq.refl true

private def vertices1199 : Vector code1199.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1199.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1199.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1199.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1199.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1199.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1199.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1199.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1199.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1199.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1199.extra 4))⟩]

private def edges1199 : List (code1199.Vertex × code1199.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1199.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1199.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1199.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1199.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1199.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1199.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1199.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1199.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1199.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1199.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1199.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1199.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1199.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1199.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1199.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1199.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1199.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1199.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1199.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1199.extra 4))⟩, Sum.inl 3)]

private theorem increasing1199 : MostafaCompact.increasing (vertices1199.toList.map (vertexKey code1199)) = true := Eq.refl true

private theorem verticesChecked1199 : (letI := codeOrder code1199; vertexVector code1199.Vertex) = vertices1199 :=
  vertexVector_of_increasing code1199 vertices1199 increasing1199

private theorem edgesChecked1199 : ((orderedEdges code1199) == edges1199) = true := Eq.refl true

private theorem adjRaw1199 : ((predecessorsFrom code1199 vertices1199 edges1199).toList == adj1199.toList) = true := Eq.refl true

private theorem adjChecked1199 : (letI := codeOrder code1199; indexedPredecessors code1199.graph) = adj1199 := by
  rw [← predecessorsFrom_eq, verticesChecked1199, beq_iff_eq.mp edgesChecked1199]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1199)

private theorem serial1199 : serialCode code1199 = [16, 288, 309, 560, 565] := Eq.refl [16, 288, 309, 560, 565]

private theorem decoded1199 : decodeKey 4 [16, 288, 309, 560, 565] = some code1199 := by
  rw [← serial1199]
  exact decodeKey_serial code1199 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1188).take 12 = [[16, 288, 306, 562, 566], [16, 288, 306, 563, 565], [16, 288, 306, 564, 564], [16, 288, 307, 560, 567], [16, 288, 307, 561, 566], [16, 288, 307, 562, 565], [16, 288, 307, 563, 564], [16, 288, 308, 560, 566], [16, 288, 308, 561, 565], [16, 288, 308, 562, 564], [16, 288, 308, 563, 563], [16, 288, 309, 560, 565]] :=
  Eq.refl [[16, 288, 306, 562, 566], [16, 288, 306, 563, 565], [16, 288, 306, 564, 564], [16, 288, 307, 560, 567], [16, 288, 307, 561, 566], [16, 288, 307, 562, 565], [16, 288, 307, 563, 564], [16, 288, 308, 560, 566], [16, 288, 308, 561, 565], [16, 288, 308, 562, 564], [16, 288, 308, 563, 563], [16, 288, 309, 560, 565]]

theorem slice1188 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1188 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1188 (MostafaFinal.strict_of_compact code1188 adj1188 witness1188
    scaled1188 2 adjChecked1188.symm bfs1188 scores1188 margin1188)
  (scoresOn_cons decoded1189 (MostafaFinal.strict_of_compact code1189 adj1189 witness1189
    scaled1189 6 adjChecked1189.symm bfs1189 scores1189 margin1189)
  (scoresOn_cons decoded1190 (MostafaFinal.strict_of_compact code1190 adj1190 witness1190
    scaled1190 2 adjChecked1190.symm bfs1190 scores1190 margin1190)
  (scoresOn_cons decoded1191 (MostafaFinal.strict_of_compact code1191 adj1191 witness1191
    scaled1191 2 adjChecked1191.symm bfs1191 scores1191 margin1191)
  (scoresOn_cons decoded1192 (MostafaFinal.strict_of_compact code1192 adj1192 witness1192
    scaled1192 2 adjChecked1192.symm bfs1192 scores1192 margin1192)
  (scoresOn_cons decoded1193 (MostafaFinal.strict_of_compact code1193 adj1193 witness1193
    scaled1193 2 adjChecked1193.symm bfs1193 scores1193 margin1193)
  (scoresOn_cons decoded1194 (MostafaFinal.strict_of_compact code1194 adj1194 witness1194
    scaled1194 2 adjChecked1194.symm bfs1194 scores1194 margin1194)
  (scoresOn_cons decoded1195 (MostafaFinal.strict_of_compact code1195 adj1195 witness1195
    scaled1195 2 adjChecked1195.symm bfs1195 scores1195 margin1195)
  (scoresOn_cons decoded1196 (MostafaFinal.strict_of_compact code1196 adj1196 witness1196
    scaled1196 6 adjChecked1196.symm bfs1196 scores1196 margin1196)
  (scoresOn_cons decoded1197 (MostafaFinal.strict_of_compact code1197 adj1197 witness1197
    scaled1197 2 adjChecked1197.symm bfs1197 scores1197 margin1197)
  (scoresOn_cons decoded1198 (MostafaFinal.strict_of_compact code1198 adj1198 witness1198
    scaled1198 6 adjChecked1198.symm bfs1198 scores1198 margin1198)
  (scoresOn_cons decoded1199 (MostafaFinal.strict_of_compact code1199 adj1199 witness1199
    scaled1199 2 adjChecked1199.symm bfs1199 scores1199 margin1199)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1188N12
