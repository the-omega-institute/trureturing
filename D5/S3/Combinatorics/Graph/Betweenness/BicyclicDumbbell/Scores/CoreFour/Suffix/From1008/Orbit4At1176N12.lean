/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1176N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1176 through 1187. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1176N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1176 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 1, 9].get⟩

private def adj1176 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 5], [1, 4, 13], [2, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1176 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 2), (2, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(6, 1), (5, 1), (4, 1), (6, 3), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 1), (5, 1), (6, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (6, 3), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (3, 1), (4, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1176 : Vector Nat 14 := #v[0, 112, 139, 139, 40, 119, 105, 91, 77, 70, 77, 91, 105, 119]

private theorem bfs1176 : bfsCheck 14 (adjData adj1176) (witnessData witness1176) = true := Eq.refl true

private theorem scores1176 : scoresCheck 14 6 (witnessData witness1176) scaled1176.toList = true := Eq.refl true

private theorem margin1176 : marginCheck 14 (adjData adj1176) scaled1176.toList = true := Eq.refl true

private def vertices1176 : Vector code1176.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1176.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1176.extra 4))⟩]

private def edges1176 : List (code1176.Vertex × code1176.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1176.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1176.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1176.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1176.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1176.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1176.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1176.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1176.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1176.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1176.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1176.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1176.extra 4))⟩, Sum.inl 3)]

private theorem increasing1176 : MostafaCompact.increasing (vertices1176.toList.map (vertexKey code1176)) = true := Eq.refl true

private theorem verticesChecked1176 : (letI := codeOrder code1176; vertexVector code1176.Vertex) = vertices1176 :=
  vertexVector_of_increasing code1176 vertices1176 increasing1176

private theorem edgesChecked1176 : ((orderedEdges code1176) == edges1176) = true := Eq.refl true

private theorem adjRaw1176 : ((predecessorsFrom code1176 vertices1176 edges1176).toList == adj1176.toList) = true := Eq.refl true

private theorem adjChecked1176 : (letI := codeOrder code1176; indexedPredecessors code1176.graph) = adj1176 := by
  rw [← predecessorsFrom_eq, verticesChecked1176, beq_iff_eq.mp edgesChecked1176]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1176)

private theorem serial1176 : serialCode code1176 = [16, 288, 304, 561, 569] := Eq.refl [16, 288, 304, 561, 569]

private theorem decoded1176 : decodeKey 4 [16, 288, 304, 561, 569] = some code1176 := by
  rw [← serial1176]
  exact decodeKey_serial code1176 (by decide) (by decide +kernel)

private def code1177 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 2, 8].get⟩

private def adj1177 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 5, 13], [2, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1177 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (5, 1), (4, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1177 : Vector Nat 14 := #v[0, 44, 48, 48, 9, 9, 38, 32, 26, 21, 21, 26, 32, 38]

private theorem bfs1177 : bfsCheck 14 (adjData adj1177) (witnessData witness1177) = true := Eq.refl true

private theorem scores1177 : scoresCheck 14 2 (witnessData witness1177) scaled1177.toList = true := Eq.refl true

private theorem margin1177 : marginCheck 14 (adjData adj1177) scaled1177.toList = true := Eq.refl true

private def vertices1177 : Vector code1177.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1177.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1177.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1177.extra 4))⟩]

private def edges1177 : List (code1177.Vertex × code1177.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1177.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1177.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1177.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1177.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1177.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1177.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1177.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1177.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1177.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1177.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1177.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1177.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1177.extra 4))⟩, Sum.inl 3)]

private theorem increasing1177 : MostafaCompact.increasing (vertices1177.toList.map (vertexKey code1177)) = true := Eq.refl true

private theorem verticesChecked1177 : (letI := codeOrder code1177; vertexVector code1177.Vertex) = vertices1177 :=
  vertexVector_of_increasing code1177 vertices1177 increasing1177

private theorem edgesChecked1177 : ((orderedEdges code1177) == edges1177) = true := Eq.refl true

private theorem adjRaw1177 : ((predecessorsFrom code1177 vertices1177 edges1177).toList == adj1177.toList) = true := Eq.refl true

private theorem adjChecked1177 : (letI := codeOrder code1177; indexedPredecessors code1177.graph) = adj1177 := by
  rw [← predecessorsFrom_eq, verticesChecked1177, beq_iff_eq.mp edgesChecked1177]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1177)

private theorem serial1177 : serialCode code1177 = [16, 288, 304, 562, 568] := Eq.refl [16, 288, 304, 562, 568]

private theorem decoded1177 : decodeKey 4 [16, 288, 304, 562, 568] = some code1177 := by
  rw [← serial1177]
  exact decodeKey_serial code1177 (by decide) (by decide +kernel)

private def code1178 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 3, 7].get⟩

private def adj1178 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 6, 13], [2, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1178 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (5, 1), (6, 3), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (3, 1), (6, 3), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1178 : Vector Nat 14 := #v[0, 142, 161, 161, 44, 28, 44, 108, 84, 62, 52, 62, 84, 108]

private theorem bfs1178 : bfsCheck 14 (adjData adj1178) (witnessData witness1178) = true := Eq.refl true

private theorem scores1178 : scoresCheck 14 6 (witnessData witness1178) scaled1178.toList = true := Eq.refl true

private theorem margin1178 : marginCheck 14 (adjData adj1178) scaled1178.toList = true := Eq.refl true

private def vertices1178 : Vector code1178.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1178.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1178.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1178.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1178.extra 4))⟩]

private def edges1178 : List (code1178.Vertex × code1178.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1178.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1178.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1178.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1178.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1178.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1178.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1178.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1178.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1178.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1178.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1178.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1178.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1178.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1178.extra 4))⟩, Sum.inl 3)]

private theorem increasing1178 : MostafaCompact.increasing (vertices1178.toList.map (vertexKey code1178)) = true := Eq.refl true

private theorem verticesChecked1178 : (letI := codeOrder code1178; vertexVector code1178.Vertex) = vertices1178 :=
  vertexVector_of_increasing code1178 vertices1178 increasing1178

private theorem edgesChecked1178 : ((orderedEdges code1178) == edges1178) = true := Eq.refl true

private theorem adjRaw1178 : ((predecessorsFrom code1178 vertices1178 edges1178).toList == adj1178.toList) = true := Eq.refl true

private theorem adjChecked1178 : (letI := codeOrder code1178; indexedPredecessors code1178.graph) = adj1178 := by
  rw [← predecessorsFrom_eq, verticesChecked1178, beq_iff_eq.mp edgesChecked1178]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1178)

private theorem serial1178 : serialCode code1178 = [16, 288, 304, 563, 567] := Eq.refl [16, 288, 304, 563, 567]

private theorem decoded1178 : decodeKey 4 [16, 288, 304, 563, 567] = some code1178 := by
  rw [← serial1178]
  exact decodeKey_serial code1178 (by decide) (by decide +kernel)

private def code1179 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 4, 6].get⟩

private def adj1179 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 8], [1, 7, 13], [2, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1179 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1179 : Vector Nat 14 := #v[0, 48, 56, 56, 20, 11, 11, 20, 32, 22, 15, 15, 22, 32]

private theorem bfs1179 : bfsCheck 14 (adjData adj1179) (witnessData witness1179) = true := Eq.refl true

private theorem scores1179 : scoresCheck 14 2 (witnessData witness1179) scaled1179.toList = true := Eq.refl true

private theorem margin1179 : marginCheck 14 (adjData adj1179) scaled1179.toList = true := Eq.refl true

private def vertices1179 : Vector code1179.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1179.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1179.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1179.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1179.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1179.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1179.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1179.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1179.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1179.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1179.extra 4))⟩]

private def edges1179 : List (code1179.Vertex × code1179.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1179.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1179.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1179.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1179.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1179.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1179.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1179.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1179.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1179.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1179.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1179.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1179.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1179.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1179.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1179.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1179.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1179.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1179.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1179.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1179.extra 4))⟩, Sum.inl 3)]

private theorem increasing1179 : MostafaCompact.increasing (vertices1179.toList.map (vertexKey code1179)) = true := Eq.refl true

private theorem verticesChecked1179 : (letI := codeOrder code1179; vertexVector code1179.Vertex) = vertices1179 :=
  vertexVector_of_increasing code1179 vertices1179 increasing1179

private theorem edgesChecked1179 : ((orderedEdges code1179) == edges1179) = true := Eq.refl true

private theorem adjRaw1179 : ((predecessorsFrom code1179 vertices1179 edges1179).toList == adj1179.toList) = true := Eq.refl true

private theorem adjChecked1179 : (letI := codeOrder code1179; indexedPredecessors code1179.graph) = adj1179 := by
  rw [← predecessorsFrom_eq, verticesChecked1179, beq_iff_eq.mp edgesChecked1179]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1179)

private theorem serial1179 : serialCode code1179 = [16, 288, 304, 564, 566] := Eq.refl [16, 288, 304, 564, 566]

private theorem decoded1179 : decodeKey 4 [16, 288, 304, 564, 566] = some code1179 := by
  rw [← serial1179]
  exact decodeKey_serial code1179 (by decide) (by decide +kernel)

private def code1180 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 0, 5, 5].get⟩

private def adj1180 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 3], [1, 4, 9], [1, 8, 13], [2, 5], [4, 6], [5, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1180 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(5, 2), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1180 : Vector Nat 14 := #v[0, 148, 173, 173, 81, 50, 37, 50, 81, 81, 50, 37, 50, 81]

private theorem bfs1180 : bfsCheck 14 (adjData adj1180) (witnessData witness1180) = true := Eq.refl true

private theorem scores1180 : scoresCheck 14 6 (witnessData witness1180) scaled1180.toList = true := Eq.refl true

private theorem margin1180 : marginCheck 14 (adjData adj1180) scaled1180.toList = true := Eq.refl true

private def vertices1180 : Vector code1180.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1180.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1180.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1180.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1180.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1180.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1180.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1180.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1180.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1180.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1180.extra 4))⟩]

private def edges1180 : List (code1180.Vertex × code1180.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1180.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1180.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1180.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1180.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1180.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1180.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1180.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1180.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1180.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1180.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1180.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1180.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1180.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1180.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1180.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1180.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1180.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1180.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1180.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1180.extra 4))⟩, Sum.inl 3)]

private theorem increasing1180 : MostafaCompact.increasing (vertices1180.toList.map (vertexKey code1180)) = true := Eq.refl true

private theorem verticesChecked1180 : (letI := codeOrder code1180; vertexVector code1180.Vertex) = vertices1180 :=
  vertexVector_of_increasing code1180 vertices1180 increasing1180

private theorem edgesChecked1180 : ((orderedEdges code1180) == edges1180) = true := Eq.refl true

private theorem adjRaw1180 : ((predecessorsFrom code1180 vertices1180 edges1180).toList == adj1180.toList) = true := Eq.refl true

private theorem adjChecked1180 : (letI := codeOrder code1180; indexedPredecessors code1180.graph) = adj1180 := by
  rw [← predecessorsFrom_eq, verticesChecked1180, beq_iff_eq.mp edgesChecked1180]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1180)

private theorem serial1180 : serialCode code1180 = [16, 288, 304, 565, 565] := Eq.refl [16, 288, 304, 565, 565]

private theorem decoded1180 : decodeKey 4 [16, 288, 304, 565, 565] = some code1180 := by
  rw [← serial1180]
  exact decodeKey_serial code1180 (by decide) (by decide +kernel)

private def code1181 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 0, 9].get⟩

private def adj1181 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 4, 13], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1181 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1181 : Vector Nat 14 := #v[0, 29, 58, 51, 10, 42, 36, 30, 24, 20, 22, 28, 34, 40]

private theorem bfs1181 : bfsCheck 14 (adjData adj1181) (witnessData witness1181) = true := Eq.refl true

private theorem scores1181 : scoresCheck 14 2 (witnessData witness1181) scaled1181.toList = true := Eq.refl true

private theorem margin1181 : marginCheck 14 (adjData adj1181) scaled1181.toList = true := Eq.refl true

private def vertices1181 : Vector code1181.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1181.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1181.extra 4))⟩]

private def edges1181 : List (code1181.Vertex × code1181.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1181.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1181.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1181.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1181.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1181.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1181.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1181.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1181.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1181.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1181.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1181.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1181.extra 4))⟩, Sum.inl 3)]

private theorem increasing1181 : MostafaCompact.increasing (vertices1181.toList.map (vertexKey code1181)) = true := Eq.refl true

private theorem verticesChecked1181 : (letI := codeOrder code1181; vertexVector code1181.Vertex) = vertices1181 :=
  vertexVector_of_increasing code1181 vertices1181 increasing1181

private theorem edgesChecked1181 : ((orderedEdges code1181) == edges1181) = true := Eq.refl true

private theorem adjRaw1181 : ((predecessorsFrom code1181 vertices1181 edges1181).toList == adj1181.toList) = true := Eq.refl true

private theorem adjChecked1181 : (letI := codeOrder code1181; indexedPredecessors code1181.graph) = adj1181 := by
  rw [← predecessorsFrom_eq, verticesChecked1181, beq_iff_eq.mp edgesChecked1181]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1181)

private theorem serial1181 : serialCode code1181 = [16, 288, 305, 560, 569] := Eq.refl [16, 288, 305, 560, 569]

private theorem decoded1181 : decodeKey 4 [16, 288, 305, 560, 569] = some code1181 := by
  rw [← serial1181]
  exact decodeKey_serial code1181 (by decide) (by decide +kernel)

private def code1182 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 1, 8].get⟩

private def adj1182 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 6], [4, 5, 13], [1, 3], [2, 3], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1182 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1182 : Vector Nat 14 := #v[0, 33, 49, 45, 18, 20, 39, 33, 27, 22, 21, 25, 31, 37]

private theorem bfs1182 : bfsCheck 14 (adjData adj1182) (witnessData witness1182) = true := Eq.refl true

private theorem scores1182 : scoresCheck 14 2 (witnessData witness1182) scaled1182.toList = true := Eq.refl true

private theorem margin1182 : marginCheck 14 (adjData adj1182) scaled1182.toList = true := Eq.refl true

private def vertices1182 : Vector code1182.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1182.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1182.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1182.extra 4))⟩]

private def edges1182 : List (code1182.Vertex × code1182.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1182.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1182.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1182.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1182.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1182.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1182.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1182.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1182.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1182.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1182.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1182.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1182.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1182.extra 4))⟩, Sum.inl 3)]

private theorem increasing1182 : MostafaCompact.increasing (vertices1182.toList.map (vertexKey code1182)) = true := Eq.refl true

private theorem verticesChecked1182 : (letI := codeOrder code1182; vertexVector code1182.Vertex) = vertices1182 :=
  vertexVector_of_increasing code1182 vertices1182 increasing1182

private theorem edgesChecked1182 : ((orderedEdges code1182) == edges1182) = true := Eq.refl true

private theorem adjRaw1182 : ((predecessorsFrom code1182 vertices1182 edges1182).toList == adj1182.toList) = true := Eq.refl true

private theorem adjChecked1182 : (letI := codeOrder code1182; indexedPredecessors code1182.graph) = adj1182 := by
  rw [← predecessorsFrom_eq, verticesChecked1182, beq_iff_eq.mp edgesChecked1182]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1182)

private theorem serial1182 : serialCode code1182 = [16, 288, 305, 561, 568] := Eq.refl [16, 288, 305, 561, 568]

private theorem decoded1182 : decodeKey 4 [16, 288, 305, 561, 568] = some code1182 := by
  rw [← serial1182]
  exact decodeKey_serial code1182 (by decide) (by decide +kernel)

private def code1183 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 2, 7].get⟩

private def adj1183 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 6, 13], [1, 3], [2, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1183 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1183 : Vector Nat 14 := #v[0, 39, 49, 45, 24, 16, 15, 36, 30, 24, 20, 22, 28, 34]

private theorem bfs1183 : bfsCheck 14 (adjData adj1183) (witnessData witness1183) = true := Eq.refl true

private theorem scores1183 : scoresCheck 14 2 (witnessData witness1183) scaled1183.toList = true := Eq.refl true

private theorem margin1183 : marginCheck 14 (adjData adj1183) scaled1183.toList = true := Eq.refl true

private def vertices1183 : Vector code1183.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1183.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1183.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1183.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1183.extra 4))⟩]

private def edges1183 : List (code1183.Vertex × code1183.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1183.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1183.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1183.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1183.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1183.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1183.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1183.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1183.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1183.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1183.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1183.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1183.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1183.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1183.extra 4))⟩, Sum.inl 3)]

private theorem increasing1183 : MostafaCompact.increasing (vertices1183.toList.map (vertexKey code1183)) = true := Eq.refl true

private theorem verticesChecked1183 : (letI := codeOrder code1183; vertexVector code1183.Vertex) = vertices1183 :=
  vertexVector_of_increasing code1183 vertices1183 increasing1183

private theorem edgesChecked1183 : ((orderedEdges code1183) == edges1183) = true := Eq.refl true

private theorem adjRaw1183 : ((predecessorsFrom code1183 vertices1183 edges1183).toList == adj1183.toList) = true := Eq.refl true

private theorem adjChecked1183 : (letI := codeOrder code1183; indexedPredecessors code1183.graph) = adj1183 := by
  rw [← predecessorsFrom_eq, verticesChecked1183, beq_iff_eq.mp edgesChecked1183]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1183)

private theorem serial1183 : serialCode code1183 = [16, 288, 305, 562, 567] := Eq.refl [16, 288, 305, 562, 567]

private theorem decoded1183 : decodeKey 4 [16, 288, 305, 562, 567] = some code1183 := by
  rw [← serial1183]
  exact decodeKey_serial code1183 (by decide) (by decide +kernel)

private def code1184 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 3, 6].get⟩

private def adj1184 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 7, 13], [1, 3], [2, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1184 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 2), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1184 : Vector Nat 14 := #v[0, 42, 51, 47, 27, 18, 14, 16, 33, 25, 19, 18, 23, 31]

private theorem bfs1184 : bfsCheck 14 (adjData adj1184) (witnessData witness1184) = true := Eq.refl true

private theorem scores1184 : scoresCheck 14 2 (witnessData witness1184) scaled1184.toList = true := Eq.refl true

private theorem margin1184 : marginCheck 14 (adjData adj1184) scaled1184.toList = true := Eq.refl true

private def vertices1184 : Vector code1184.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1184.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1184.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1184.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1184.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1184.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1184.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1184.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1184.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1184.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1184.extra 4))⟩]

private def edges1184 : List (code1184.Vertex × code1184.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1184.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1184.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1184.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1184.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1184.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1184.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1184.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1184.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1184.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1184.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1184.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1184.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1184.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1184.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1184.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1184.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1184.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1184.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1184.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1184.extra 4))⟩, Sum.inl 3)]

private theorem increasing1184 : MostafaCompact.increasing (vertices1184.toList.map (vertexKey code1184)) = true := Eq.refl true

private theorem verticesChecked1184 : (letI := codeOrder code1184; vertexVector code1184.Vertex) = vertices1184 :=
  vertexVector_of_increasing code1184 vertices1184 increasing1184

private theorem edgesChecked1184 : ((orderedEdges code1184) == edges1184) = true := Eq.refl true

private theorem adjRaw1184 : ((predecessorsFrom code1184 vertices1184 edges1184).toList == adj1184.toList) = true := Eq.refl true

private theorem adjChecked1184 : (letI := codeOrder code1184; indexedPredecessors code1184.graph) = adj1184 := by
  rw [← predecessorsFrom_eq, verticesChecked1184, beq_iff_eq.mp edgesChecked1184]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1184)

private theorem serial1184 : serialCode code1184 = [16, 288, 305, 563, 566] := Eq.refl [16, 288, 305, 563, 566]

private theorem decoded1184 : decodeKey 4 [16, 288, 305, 563, 566] = some code1184 := by
  rw [← serial1184]
  exact decodeKey_serial code1184 (by decide) (by decide +kernel)

private def code1185 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 4, 5].get⟩

private def adj1185 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 5, 9], [4, 8, 13], [1, 3], [2, 6], [5, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1185 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1185 : Vector Nat 14 := #v[0, 43, 53, 49, 28, 23, 16, 15, 21, 28, 20, 16, 18, 26]

private theorem bfs1185 : bfsCheck 14 (adjData adj1185) (witnessData witness1185) = true := Eq.refl true

private theorem scores1185 : scoresCheck 14 2 (witnessData witness1185) scaled1185.toList = true := Eq.refl true

private theorem margin1185 : marginCheck 14 (adjData adj1185) scaled1185.toList = true := Eq.refl true

private def vertices1185 : Vector code1185.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1185.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1185.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1185.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1185.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1185.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1185.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1185.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1185.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1185.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1185.extra 4))⟩]

private def edges1185 : List (code1185.Vertex × code1185.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1185.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1185.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1185.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1185.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1185.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1185.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1185.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1185.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1185.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1185.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1185.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1185.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1185.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1185.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1185.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1185.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1185.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1185.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1185.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1185.extra 4))⟩, Sum.inl 3)]

private theorem increasing1185 : MostafaCompact.increasing (vertices1185.toList.map (vertexKey code1185)) = true := Eq.refl true

private theorem verticesChecked1185 : (letI := codeOrder code1185; vertexVector code1185.Vertex) = vertices1185 :=
  vertexVector_of_increasing code1185 vertices1185 increasing1185

private theorem edgesChecked1185 : ((orderedEdges code1185) == edges1185) = true := Eq.refl true

private theorem adjRaw1185 : ((predecessorsFrom code1185 vertices1185 edges1185).toList == adj1185.toList) = true := Eq.refl true

private theorem adjChecked1185 : (letI := codeOrder code1185; indexedPredecessors code1185.graph) = adj1185 := by
  rw [← predecessorsFrom_eq, verticesChecked1185, beq_iff_eq.mp edgesChecked1185]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1185)

private theorem serial1185 : serialCode code1185 = [16, 288, 305, 564, 565] := Eq.refl [16, 288, 305, 564, 565]

private theorem decoded1185 : decodeKey 4 [16, 288, 305, 564, 565] = some code1185 := by
  rw [← serial1185]
  exact decodeKey_serial code1185 (by decide) (by decide +kernel)

private def code1186 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 0, 8].get⟩

private def adj1186 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 5, 13], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1186 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (6, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1186 : Vector Nat 14 := #v[0, 34, 67, 56, 4, 10, 41, 33, 25, 18, 17, 23, 31, 39]

private theorem bfs1186 : bfsCheck 14 (adjData adj1186) (witnessData witness1186) = true := Eq.refl true

private theorem scores1186 : scoresCheck 14 2 (witnessData witness1186) scaled1186.toList = true := Eq.refl true

private theorem margin1186 : marginCheck 14 (adjData adj1186) scaled1186.toList = true := Eq.refl true

private def vertices1186 : Vector code1186.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1186.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1186.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1186.extra 4))⟩]

private def edges1186 : List (code1186.Vertex × code1186.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1186.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1186.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1186.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1186.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1186.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1186.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1186.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1186.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1186.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1186.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1186.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1186.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1186.extra 4))⟩, Sum.inl 3)]

private theorem increasing1186 : MostafaCompact.increasing (vertices1186.toList.map (vertexKey code1186)) = true := Eq.refl true

private theorem verticesChecked1186 : (letI := codeOrder code1186; vertexVector code1186.Vertex) = vertices1186 :=
  vertexVector_of_increasing code1186 vertices1186 increasing1186

private theorem edgesChecked1186 : ((orderedEdges code1186) == edges1186) = true := Eq.refl true

private theorem adjRaw1186 : ((predecessorsFrom code1186 vertices1186 edges1186).toList == adj1186.toList) = true := Eq.refl true

private theorem adjChecked1186 : (letI := codeOrder code1186; indexedPredecessors code1186.graph) = adj1186 := by
  rw [← predecessorsFrom_eq, verticesChecked1186, beq_iff_eq.mp edgesChecked1186]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1186)

private theorem serial1186 : serialCode code1186 = [16, 288, 306, 560, 568] := Eq.refl [16, 288, 306, 560, 568]

private theorem decoded1186 : decodeKey 4 [16, 288, 306, 560, 568] = some code1186 := by
  rw [← serial1186]
  exact decodeKey_serial code1186 (by decide) (by decide +kernel)

private def code1187 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 1, 7].get⟩

private def adj1187 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2, 4], [1, 6, 7], [5, 6, 13], [1, 5], [3, 4], [2, 3], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [3, 12]]

private def witness1187 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 3), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (6, 2), (5, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 3), (6, 3), (5, 2), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1187 : Vector Nat 14 := #v[0, 113, 174, 147, 45, 52, 81, 113, 89, 67, 54, 59, 79, 103]

private theorem bfs1187 : bfsCheck 14 (adjData adj1187) (witnessData witness1187) = true := Eq.refl true

private theorem scores1187 : scoresCheck 14 6 (witnessData witness1187) scaled1187.toList = true := Eq.refl true

private theorem margin1187 : marginCheck 14 (adjData adj1187) scaled1187.toList = true := Eq.refl true

private def vertices1187 : Vector code1187.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1187.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1187.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1187.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1187.extra 4))⟩]

private def edges1187 : List (code1187.Vertex × code1187.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1187.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1187.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1187.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1187.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1187.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1187.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1187.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1187.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1187.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1187.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1187.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1187.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1187.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1187.extra 4))⟩, Sum.inl 3)]

private theorem increasing1187 : MostafaCompact.increasing (vertices1187.toList.map (vertexKey code1187)) = true := Eq.refl true

private theorem verticesChecked1187 : (letI := codeOrder code1187; vertexVector code1187.Vertex) = vertices1187 :=
  vertexVector_of_increasing code1187 vertices1187 increasing1187

private theorem edgesChecked1187 : ((orderedEdges code1187) == edges1187) = true := Eq.refl true

private theorem adjRaw1187 : ((predecessorsFrom code1187 vertices1187 edges1187).toList == adj1187.toList) = true := Eq.refl true

private theorem adjChecked1187 : (letI := codeOrder code1187; indexedPredecessors code1187.graph) = adj1187 := by
  rw [← predecessorsFrom_eq, verticesChecked1187, beq_iff_eq.mp edgesChecked1187]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1187)

private theorem serial1187 : serialCode code1187 = [16, 288, 306, 561, 567] := Eq.refl [16, 288, 306, 561, 567]

private theorem decoded1187 : decodeKey 4 [16, 288, 306, 561, 567] = some code1187 := by
  rw [← serial1187]
  exact decodeKey_serial code1187 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1176).take 12 = [[16, 288, 304, 561, 569], [16, 288, 304, 562, 568], [16, 288, 304, 563, 567], [16, 288, 304, 564, 566], [16, 288, 304, 565, 565], [16, 288, 305, 560, 569], [16, 288, 305, 561, 568], [16, 288, 305, 562, 567], [16, 288, 305, 563, 566], [16, 288, 305, 564, 565], [16, 288, 306, 560, 568], [16, 288, 306, 561, 567]] :=
  Eq.refl [[16, 288, 304, 561, 569], [16, 288, 304, 562, 568], [16, 288, 304, 563, 567], [16, 288, 304, 564, 566], [16, 288, 304, 565, 565], [16, 288, 305, 560, 569], [16, 288, 305, 561, 568], [16, 288, 305, 562, 567], [16, 288, 305, 563, 566], [16, 288, 305, 564, 565], [16, 288, 306, 560, 568], [16, 288, 306, 561, 567]]

theorem slice1176 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1176 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1176 (MostafaFinal.strict_of_compact code1176 adj1176 witness1176
    scaled1176 6 adjChecked1176.symm bfs1176 scores1176 margin1176)
  (scoresOn_cons decoded1177 (MostafaFinal.strict_of_compact code1177 adj1177 witness1177
    scaled1177 2 adjChecked1177.symm bfs1177 scores1177 margin1177)
  (scoresOn_cons decoded1178 (MostafaFinal.strict_of_compact code1178 adj1178 witness1178
    scaled1178 6 adjChecked1178.symm bfs1178 scores1178 margin1178)
  (scoresOn_cons decoded1179 (MostafaFinal.strict_of_compact code1179 adj1179 witness1179
    scaled1179 2 adjChecked1179.symm bfs1179 scores1179 margin1179)
  (scoresOn_cons decoded1180 (MostafaFinal.strict_of_compact code1180 adj1180 witness1180
    scaled1180 6 adjChecked1180.symm bfs1180 scores1180 margin1180)
  (scoresOn_cons decoded1181 (MostafaFinal.strict_of_compact code1181 adj1181 witness1181
    scaled1181 2 adjChecked1181.symm bfs1181 scores1181 margin1181)
  (scoresOn_cons decoded1182 (MostafaFinal.strict_of_compact code1182 adj1182 witness1182
    scaled1182 2 adjChecked1182.symm bfs1182 scores1182 margin1182)
  (scoresOn_cons decoded1183 (MostafaFinal.strict_of_compact code1183 adj1183 witness1183
    scaled1183 2 adjChecked1183.symm bfs1183 scores1183 margin1183)
  (scoresOn_cons decoded1184 (MostafaFinal.strict_of_compact code1184 adj1184 witness1184
    scaled1184 2 adjChecked1184.symm bfs1184 scores1184 margin1184)
  (scoresOn_cons decoded1185 (MostafaFinal.strict_of_compact code1185 adj1185 witness1185
    scaled1185 2 adjChecked1185.symm bfs1185 scores1185 margin1185)
  (scoresOn_cons decoded1186 (MostafaFinal.strict_of_compact code1186 adj1186 witness1186
    scaled1186 2 adjChecked1186.symm bfs1186 scores1186 margin1186)
  (scoresOn_cons decoded1187 (MostafaFinal.strict_of_compact code1187 adj1187 witness1187
    scaled1187 6 adjChecked1187.symm bfs1187 scores1187 margin1187)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1176N12
