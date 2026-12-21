/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1224N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1224 through 1235. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1224N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1224 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 4, 2, 3].get⟩

private def adj1224 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [8, 10, 13], [1, 6], [5, 7], [6, 8], [4, 7], [2, 10], [4, 9], [2, 12], [11, 13], [4, 12]]

private def witness1224 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1224 : Vector Nat 14 := #v[0, 46, 51, 41, 40, 25, 23, 25, 29, 21, 19, 20, 16, 16]

private theorem bfs1224 : bfsCheck 14 (adjData adj1224) (witnessData witness1224) = true := Eq.refl true

private theorem scores1224 : scoresCheck 14 2 (witnessData witness1224) scaled1224.toList = true := Eq.refl true

private theorem margin1224 : marginCheck 14 (adjData adj1224) scaled1224.toList = true := Eq.refl true

private def vertices1224 : Vector code1224.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1224.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1224.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1224.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1224.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1224.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1224.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1224.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1224.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1224.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1224.extra 4))⟩]

private def edges1224 : List (code1224.Vertex × code1224.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1224.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1224.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1224.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1224.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1224.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1224.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1224.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1224.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1224.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1224.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1224.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1224.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1224.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1224.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1224.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1224.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1224.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1224.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1224.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1224.extra 4))⟩, Sum.inl 3)]

private theorem increasing1224 : MostafaCompact.increasing (vertices1224.toList.map (vertexKey code1224)) = true := Eq.refl true

private theorem verticesChecked1224 : (letI := codeOrder code1224; vertexVector code1224.Vertex) = vertices1224 :=
  vertexVector_of_increasing code1224 vertices1224 increasing1224

private theorem edgesChecked1224 : ((orderedEdges code1224) == edges1224) = true := Eq.refl true

private theorem adjRaw1224 : ((predecessorsFrom code1224 vertices1224 edges1224).toList == adj1224.toList) = true := Eq.refl true

private theorem adjChecked1224 : (letI := codeOrder code1224; indexedPredecessors code1224.graph) = adj1224 := by
  rw [← predecessorsFrom_eq, verticesChecked1224, beq_iff_eq.mp edgesChecked1224]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1224)

private theorem serial1224 : serialCode code1224 = [16, 289, 308, 562, 563] := Eq.refl [16, 289, 308, 562, 563]

private theorem decoded1224 : decodeKey 4 [16, 289, 308, 562, 563] = some code1224 := by
  rw [← serial1224]
  exact decodeKey_serial code1224 (by decide) (by decide +kernel)

private def code1225 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 0, 4].get⟩

private def adj1225 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 9, 13], [1, 6], [5, 7], [6, 8], [7, 9], [4, 8], [2, 11], [10, 12], [11, 13], [4, 12]]

private def witness1225 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1225 : Vector Nat 14 := #v[0, 48, 65, 46, 58, 22, 16, 18, 24, 32, 21, 8, 7, 19]

private theorem bfs1225 : bfsCheck 14 (adjData adj1225) (witnessData witness1225) = true := Eq.refl true

private theorem scores1225 : scoresCheck 14 2 (witnessData witness1225) scaled1225.toList = true := Eq.refl true

private theorem margin1225 : marginCheck 14 (adjData adj1225) scaled1225.toList = true := Eq.refl true

private def vertices1225 : Vector code1225.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1225.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1225.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1225.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1225.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1225.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1225.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1225.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1225.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1225.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1225.extra 4))⟩]

private def edges1225 : List (code1225.Vertex × code1225.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1225.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1225.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1225.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1225.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1225.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1225.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1225.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1225.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1225.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1225.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1225.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1225.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1225.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1225.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1225.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1225.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1225.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1225.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1225.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1225.extra 4))⟩, Sum.inl 3)]

private theorem increasing1225 : MostafaCompact.increasing (vertices1225.toList.map (vertexKey code1225)) = true := Eq.refl true

private theorem verticesChecked1225 : (letI := codeOrder code1225; vertexVector code1225.Vertex) = vertices1225 :=
  vertexVector_of_increasing code1225 vertices1225 increasing1225

private theorem edgesChecked1225 : ((orderedEdges code1225) == edges1225) = true := Eq.refl true

private theorem adjRaw1225 : ((predecessorsFrom code1225 vertices1225 edges1225).toList == adj1225.toList) = true := Eq.refl true

private theorem adjChecked1225 : (letI := codeOrder code1225; indexedPredecessors code1225.graph) = adj1225 := by
  rw [← predecessorsFrom_eq, verticesChecked1225, beq_iff_eq.mp edgesChecked1225]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1225)

private theorem serial1225 : serialCode code1225 = [16, 289, 309, 560, 564] := Eq.refl [16, 289, 309, 560, 564]

private theorem decoded1225 : decodeKey 4 [16, 289, 309, 560, 564] = some code1225 := by
  rw [← serial1225]
  exact decodeKey_serial code1225 (by decide) (by decide +kernel)

private def code1226 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 1, 3].get⟩

private def adj1226 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [9, 10, 13], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [4, 8], [2, 12], [11, 13], [4, 12]]

private def witness1226 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 3), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 3), (5, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1226 : Vector Nat 14 := #v[0, 147, 164, 132, 137, 80, 67, 68, 78, 82, 93, 50, 31, 41]

private theorem bfs1226 : bfsCheck 14 (adjData adj1226) (witnessData witness1226) = true := Eq.refl true

private theorem scores1226 : scoresCheck 14 6 (witnessData witness1226) scaled1226.toList = true := Eq.refl true

private theorem margin1226 : marginCheck 14 (adjData adj1226) scaled1226.toList = true := Eq.refl true

private def vertices1226 : Vector code1226.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1226.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1226.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1226.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1226.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1226.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1226.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1226.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1226.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1226.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1226.extra 4))⟩]

private def edges1226 : List (code1226.Vertex × code1226.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1226.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1226.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1226.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1226.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1226.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1226.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1226.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1226.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1226.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1226.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1226.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1226.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1226.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1226.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1226.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1226.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1226.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1226.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1226.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1226.extra 4))⟩, Sum.inl 3)]

private theorem increasing1226 : MostafaCompact.increasing (vertices1226.toList.map (vertexKey code1226)) = true := Eq.refl true

private theorem verticesChecked1226 : (letI := codeOrder code1226; vertexVector code1226.Vertex) = vertices1226 :=
  vertexVector_of_increasing code1226 vertices1226 increasing1226

private theorem edgesChecked1226 : ((orderedEdges code1226) == edges1226) = true := Eq.refl true

private theorem adjRaw1226 : ((predecessorsFrom code1226 vertices1226 edges1226).toList == adj1226.toList) = true := Eq.refl true

private theorem adjChecked1226 : (letI := codeOrder code1226; indexedPredecessors code1226.graph) = adj1226 := by
  rw [← predecessorsFrom_eq, verticesChecked1226, beq_iff_eq.mp edgesChecked1226]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1226)

private theorem serial1226 : serialCode code1226 = [16, 289, 309, 561, 563] := Eq.refl [16, 289, 309, 561, 563]

private theorem decoded1226 : decodeKey 4 [16, 289, 309, 561, 563] = some code1226 := by
  rw [← serial1226]
  exact decodeKey_serial code1226 (by decide) (by decide +kernel)

private def code1227 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 5, 2, 2].get⟩

private def adj1227 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 9, 12], [1, 2], [10, 11, 13], [1, 6], [5, 7], [6, 8], [7, 11], [2, 10], [4, 9], [4, 8], [2, 13], [4, 12]]

private def witness1227 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 2), (1, 1), (2, 1), (4, 2), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 1), (5, 2), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (0, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (3, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 2), (5, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 2), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1227 : Vector Nat 14 := #v[0, 50, 48, 42, 38, 30, 26, 26, 28, 18, 16, 30, 18, 16]

private theorem bfs1227 : bfsCheck 14 (adjData adj1227) (witnessData witness1227) = true := Eq.refl true

private theorem scores1227 : scoresCheck 14 2 (witnessData witness1227) scaled1227.toList = true := Eq.refl true

private theorem margin1227 : marginCheck 14 (adjData adj1227) scaled1227.toList = true := Eq.refl true

private def vertices1227 : Vector code1227.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1227.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1227.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1227.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1227.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1227.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1227.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1227.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1227.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1227.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1227.extra 4))⟩]

private def edges1227 : List (code1227.Vertex × code1227.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1227.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1227.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1227.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1227.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1227.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1227.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1227.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1227.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1227.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1227.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1227.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1227.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1227.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1227.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1227.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1227.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1227.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1227.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1227.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1227.extra 4))⟩, Sum.inl 3)]

private theorem increasing1227 : MostafaCompact.increasing (vertices1227.toList.map (vertexKey code1227)) = true := Eq.refl true

private theorem verticesChecked1227 : (letI := codeOrder code1227; vertexVector code1227.Vertex) = vertices1227 :=
  vertexVector_of_increasing code1227 vertices1227 increasing1227

private theorem edgesChecked1227 : ((orderedEdges code1227) == edges1227) = true := Eq.refl true

private theorem adjRaw1227 : ((predecessorsFrom code1227 vertices1227 edges1227).toList == adj1227.toList) = true := Eq.refl true

private theorem adjChecked1227 : (letI := codeOrder code1227; indexedPredecessors code1227.graph) = adj1227 := by
  rw [← predecessorsFrom_eq, verticesChecked1227, beq_iff_eq.mp edgesChecked1227]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1227)

private theorem serial1227 : serialCode code1227 = [16, 289, 309, 562, 562] := Eq.refl [16, 289, 309, 562, 562]

private theorem decoded1227 : decodeKey 4 [16, 289, 309, 562, 562] = some code1227 := by
  rw [← serial1227]
  exact decodeKey_serial code1227 (by decide) (by decide +kernel)

private def code1228 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 6, 0, 3].get⟩

private def adj1228 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 12, 13], [1, 6], [5, 7], [6, 8], [7, 9], [8, 13], [2, 11], [10, 12], [4, 11], [4, 9]]

private def witness1228 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 2), (4, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (6, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1228 : Vector Nat 14 := #v[0, 52, 60, 47, 54, 29, 22, 20, 23, 28, 12, 2, 10, 35]

private theorem bfs1228 : bfsCheck 14 (adjData adj1228) (witnessData witness1228) = true := Eq.refl true

private theorem scores1228 : scoresCheck 14 2 (witnessData witness1228) scaled1228.toList = true := Eq.refl true

private theorem margin1228 : marginCheck 14 (adjData adj1228) scaled1228.toList = true := Eq.refl true

private def vertices1228 : Vector code1228.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1228.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1228.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1228.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1228.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1228.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1228.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1228.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1228.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1228.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1228.extra 2))⟩]

private def edges1228 : List (code1228.Vertex × code1228.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1228.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1228.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1228.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1228.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1228.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1228.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1228.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1228.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1228.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1228.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1228.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1228.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1228.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1228.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1228.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1228.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1228.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1228.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1228.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1228.extra 4))⟩, Sum.inl 3)]

private theorem increasing1228 : MostafaCompact.increasing (vertices1228.toList.map (vertexKey code1228)) = true := Eq.refl true

private theorem verticesChecked1228 : (letI := codeOrder code1228; vertexVector code1228.Vertex) = vertices1228 :=
  vertexVector_of_increasing code1228 vertices1228 increasing1228

private theorem edgesChecked1228 : ((orderedEdges code1228) == edges1228) = true := Eq.refl true

private theorem adjRaw1228 : ((predecessorsFrom code1228 vertices1228 edges1228).toList == adj1228.toList) = true := Eq.refl true

private theorem adjChecked1228 : (letI := codeOrder code1228; indexedPredecessors code1228.graph) = adj1228 := by
  rw [← predecessorsFrom_eq, verticesChecked1228, beq_iff_eq.mp edgesChecked1228]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1228)

private theorem serial1228 : serialCode code1228 = [16, 289, 310, 560, 563] := Eq.refl [16, 289, 310, 560, 563]

private theorem decoded1228 : decodeKey 4 [16, 289, 310, 560, 563] = some code1228 := by
  rw [← serial1228]
  exact decodeKey_serial code1228 (by decide) (by decide +kernel)

private def code1229 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 6, 1, 2].get⟩

private def adj1229 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [9, 12, 13], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [8, 13], [2, 12], [4, 11], [4, 10]]

private def witness1229 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (6, 2), (4, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (6, 2), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1229 : Vector Nat 14 := #v[0, 52, 48, 44, 40, 32, 27, 25, 26, 24, 28, 11, 9, 32]

private theorem bfs1229 : bfsCheck 14 (adjData adj1229) (witnessData witness1229) = true := Eq.refl true

private theorem scores1229 : scoresCheck 14 2 (witnessData witness1229) scaled1229.toList = true := Eq.refl true

private theorem margin1229 : marginCheck 14 (adjData adj1229) scaled1229.toList = true := Eq.refl true

private def vertices1229 : Vector code1229.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1229.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1229.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1229.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1229.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1229.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1229.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1229.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1229.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1229.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1229.extra 2))⟩]

private def edges1229 : List (code1229.Vertex × code1229.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1229.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1229.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1229.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1229.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1229.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1229.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1229.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1229.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1229.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1229.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1229.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1229.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1229.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1229.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1229.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1229.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1229.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1229.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1229.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1229.extra 4))⟩, Sum.inl 3)]

private theorem increasing1229 : MostafaCompact.increasing (vertices1229.toList.map (vertexKey code1229)) = true := Eq.refl true

private theorem verticesChecked1229 : (letI := codeOrder code1229; vertexVector code1229.Vertex) = vertices1229 :=
  vertexVector_of_increasing code1229 vertices1229 increasing1229

private theorem edgesChecked1229 : ((orderedEdges code1229) == edges1229) = true := Eq.refl true

private theorem adjRaw1229 : ((predecessorsFrom code1229 vertices1229 edges1229).toList == adj1229.toList) = true := Eq.refl true

private theorem adjChecked1229 : (letI := codeOrder code1229; indexedPredecessors code1229.graph) = adj1229 := by
  rw [← predecessorsFrom_eq, verticesChecked1229, beq_iff_eq.mp edgesChecked1229]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1229)

private theorem serial1229 : serialCode code1229 = [16, 289, 310, 561, 562] := Eq.refl [16, 289, 310, 561, 562]

private theorem decoded1229 : decodeKey 4 [16, 289, 310, 561, 562] = some code1229 := by
  rw [← serial1229]
  exact decodeKey_serial code1229 (by decide) (by decide +kernel)

private def code1230 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 7, 0, 2].get⟩

private def adj1230 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 4, 10], [1, 2], [2, 11, 13], [1, 6], [5, 7], [6, 8], [7, 9], [8, 12], [2, 11], [4, 10], [9, 13], [4, 12]]

private def witness1230 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 2), (5, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (0, 1), (1, 1), (4, 2), (3, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1230 : Vector Nat 14 := #v[0, 54, 53, 46, 48, 34, 28, 24, 24, 26, 6, 5, 30, 36]

private theorem bfs1230 : bfsCheck 14 (adjData adj1230) (witnessData witness1230) = true := Eq.refl true

private theorem scores1230 : scoresCheck 14 2 (witnessData witness1230) scaled1230.toList = true := Eq.refl true

private theorem margin1230 : marginCheck 14 (adjData adj1230) scaled1230.toList = true := Eq.refl true

private def vertices1230 : Vector code1230.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1230.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1230.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1230.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1230.extra 2))⟩]

private def edges1230 : List (code1230.Vertex × code1230.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1230.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1230.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1230.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1230.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1230.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1230.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1230.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1230.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1230.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1230.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1230.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1230.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1230.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1230.extra 4))⟩, Sum.inl 3)]

private theorem increasing1230 : MostafaCompact.increasing (vertices1230.toList.map (vertexKey code1230)) = true := Eq.refl true

private theorem verticesChecked1230 : (letI := codeOrder code1230; vertexVector code1230.Vertex) = vertices1230 :=
  vertexVector_of_increasing code1230 vertices1230 increasing1230

private theorem edgesChecked1230 : ((orderedEdges code1230) == edges1230) = true := Eq.refl true

private theorem adjRaw1230 : ((predecessorsFrom code1230 vertices1230 edges1230).toList == adj1230.toList) = true := Eq.refl true

private theorem adjChecked1230 : (letI := codeOrder code1230; indexedPredecessors code1230.graph) = adj1230 := by
  rw [← predecessorsFrom_eq, verticesChecked1230, beq_iff_eq.mp edgesChecked1230]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1230)

private theorem serial1230 : serialCode code1230 = [16, 289, 311, 560, 562] := Eq.refl [16, 289, 311, 560, 562]

private theorem decoded1230 : decodeKey 4 [16, 289, 311, 560, 562] = some code1230 := by
  rw [← serial1230]
  exact decodeKey_serial code1230 (by decide) (by decide +kernel)

private def code1231 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 7, 1, 1].get⟩

private def adj1231 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [9, 11, 13], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [8, 12], [2, 4], [10, 13], [4, 12]]

private def witness1231 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (4, 1), (7, 3), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (3, 1), (6, 3), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 3), (1, 1), (5, 2), (1, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (6, 3), (2, 1), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (5, 2), (6, 3), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (6, 3), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 2), (2, 1), (6, 2), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 2), (6, 3), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 3), (6, 3), (4, 2), (5, 2), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1231 : Vector Nat 14 := #v[0, 162, 137, 132, 119, 108, 94, 84, 82, 48, 84, 48, 90, 102]

private theorem bfs1231 : bfsCheck 14 (adjData adj1231) (witnessData witness1231) = true := Eq.refl true

private theorem scores1231 : scoresCheck 14 6 (witnessData witness1231) scaled1231.toList = true := Eq.refl true

private theorem margin1231 : marginCheck 14 (adjData adj1231) scaled1231.toList = true := Eq.refl true

private def vertices1231 : Vector code1231.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1231.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1231.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1231.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1231.extra 2))⟩]

private def edges1231 : List (code1231.Vertex × code1231.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1231.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1231.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1231.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1231.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1231.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1231.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1231.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1231.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1231.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1231.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1231.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1231.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1231.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1231.extra 4))⟩, Sum.inl 3)]

private theorem increasing1231 : MostafaCompact.increasing (vertices1231.toList.map (vertexKey code1231)) = true := Eq.refl true

private theorem verticesChecked1231 : (letI := codeOrder code1231; vertexVector code1231.Vertex) = vertices1231 :=
  vertexVector_of_increasing code1231 vertices1231 increasing1231

private theorem edgesChecked1231 : ((orderedEdges code1231) == edges1231) = true := Eq.refl true

private theorem adjRaw1231 : ((predecessorsFrom code1231 vertices1231 edges1231).toList == adj1231.toList) = true := Eq.refl true

private theorem adjChecked1231 : (letI := codeOrder code1231; indexedPredecessors code1231.graph) = adj1231 := by
  rw [← predecessorsFrom_eq, verticesChecked1231, beq_iff_eq.mp edgesChecked1231]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1231)

private theorem serial1231 : serialCode code1231 = [16, 289, 311, 561, 561] := Eq.refl [16, 289, 311, 561, 561]

private theorem decoded1231 : decodeKey 4 [16, 289, 311, 561, 561] = some code1231 := by
  rw [← serial1231]
  exact decodeKey_serial code1231 (by decide) (by decide +kernel)

private def code1232 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 0, 6].get⟩

private def adj1232 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 7, 13], [2, 3], [1, 7], [4, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1232 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (4, 1), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 2), (6, 2), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1232 : Vector Nat 14 := #v[0, 30, 61, 22, 61, 32, 22, 32, 33, 21, 11, 11, 21, 33]

private theorem bfs1232 : bfsCheck 14 (adjData adj1232) (witnessData witness1232) = true := Eq.refl true

private theorem scores1232 : scoresCheck 14 2 (witnessData witness1232) scaled1232.toList = true := Eq.refl true

private theorem margin1232 : marginCheck 14 (adjData adj1232) scaled1232.toList = true := Eq.refl true

private def vertices1232 : Vector code1232.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1232.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1232.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1232.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1232.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1232.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1232.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1232.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1232.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1232.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1232.extra 4))⟩]

private def edges1232 : List (code1232.Vertex × code1232.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1232.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1232.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1232.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1232.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1232.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1232.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1232.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1232.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1232.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1232.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1232.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1232.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1232.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1232.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1232.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1232.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1232.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1232.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1232.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1232.extra 4))⟩, Sum.inl 3)]

private theorem increasing1232 : MostafaCompact.increasing (vertices1232.toList.map (vertexKey code1232)) = true := Eq.refl true

private theorem verticesChecked1232 : (letI := codeOrder code1232; vertexVector code1232.Vertex) = vertices1232 :=
  vertexVector_of_increasing code1232 vertices1232 increasing1232

private theorem edgesChecked1232 : ((orderedEdges code1232) == edges1232) = true := Eq.refl true

private theorem adjRaw1232 : ((predecessorsFrom code1232 vertices1232 edges1232).toList == adj1232.toList) = true := Eq.refl true

private theorem adjChecked1232 : (letI := codeOrder code1232; indexedPredecessors code1232.graph) = adj1232 := by
  rw [← predecessorsFrom_eq, verticesChecked1232, beq_iff_eq.mp edgesChecked1232]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1232)

private theorem serial1232 : serialCode code1232 = [16, 290, 306, 560, 566] := Eq.refl [16, 290, 306, 560, 566]

private theorem decoded1232 : decodeKey 4 [16, 290, 306, 560, 566] = some code1232 := by
  rw [← serial1232]
  exact decodeKey_serial code1232 (by decide) (by decide +kernel)

private def code1233 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 1, 5].get⟩

private def adj1233 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [7, 8, 13], [2, 3], [1, 7], [4, 6], [2, 4], [2, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1233 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (6, 3), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 2), (6, 3), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1233 : Vector Nat 14 := #v[0, 109, 161, 77, 161, 96, 77, 96, 76, 81, 50, 37, 50, 81]

private theorem bfs1233 : bfsCheck 14 (adjData adj1233) (witnessData witness1233) = true := Eq.refl true

private theorem scores1233 : scoresCheck 14 6 (witnessData witness1233) scaled1233.toList = true := Eq.refl true

private theorem margin1233 : marginCheck 14 (adjData adj1233) scaled1233.toList = true := Eq.refl true

private def vertices1233 : Vector code1233.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1233.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1233.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1233.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1233.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1233.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1233.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1233.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1233.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1233.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1233.extra 4))⟩]

private def edges1233 : List (code1233.Vertex × code1233.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1233.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1233.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1233.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1233.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1233.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1233.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1233.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1233.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1233.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1233.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1233.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1233.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1233.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1233.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1233.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1233.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1233.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1233.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1233.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1233.extra 4))⟩, Sum.inl 3)]

private theorem increasing1233 : MostafaCompact.increasing (vertices1233.toList.map (vertexKey code1233)) = true := Eq.refl true

private theorem verticesChecked1233 : (letI := codeOrder code1233; vertexVector code1233.Vertex) = vertices1233 :=
  vertexVector_of_increasing code1233 vertices1233 increasing1233

private theorem edgesChecked1233 : ((orderedEdges code1233) == edges1233) = true := Eq.refl true

private theorem adjRaw1233 : ((predecessorsFrom code1233 vertices1233 edges1233).toList == adj1233.toList) = true := Eq.refl true

private theorem adjChecked1233 : (letI := codeOrder code1233; indexedPredecessors code1233.graph) = adj1233 := by
  rw [← predecessorsFrom_eq, verticesChecked1233, beq_iff_eq.mp edgesChecked1233]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1233)

private theorem serial1233 : serialCode code1233 = [16, 290, 306, 561, 565] := Eq.refl [16, 290, 306, 561, 565]

private theorem decoded1233 : decodeKey 4 [16, 290, 306, 561, 565] = some code1233 := by
  rw [← serial1233]
  exact decodeKey_serial code1233 (by decide) (by decide +kernel)

private def code1234 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 2, 4].get⟩

private def adj1234 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 8, 10], [1, 5], [7, 9, 13], [2, 3], [1, 7], [4, 6], [2, 9], [4, 8], [2, 11], [10, 12], [11, 13], [4, 12]]

private def witness1234 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 2), (2, 1), (5, 1), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 1), (1, 1), (5, 2), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1234 : Vector Nat 14 := #v[0, 40, 48, 28, 48, 32, 28, 32, 19, 19, 22, 15, 15, 22]

private theorem bfs1234 : bfsCheck 14 (adjData adj1234) (witnessData witness1234) = true := Eq.refl true

private theorem scores1234 : scoresCheck 14 2 (witnessData witness1234) scaled1234.toList = true := Eq.refl true

private theorem margin1234 : marginCheck 14 (adjData adj1234) scaled1234.toList = true := Eq.refl true

private def vertices1234 : Vector code1234.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1234.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1234.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1234.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1234.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1234.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1234.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1234.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1234.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1234.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1234.extra 4))⟩]

private def edges1234 : List (code1234.Vertex × code1234.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1234.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1234.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1234.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1234.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1234.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1234.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1234.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1234.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1234.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1234.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1234.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1234.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1234.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1234.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1234.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1234.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1234.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1234.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1234.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1234.extra 4))⟩, Sum.inl 3)]

private theorem increasing1234 : MostafaCompact.increasing (vertices1234.toList.map (vertexKey code1234)) = true := Eq.refl true

private theorem verticesChecked1234 : (letI := codeOrder code1234; vertexVector code1234.Vertex) = vertices1234 :=
  vertexVector_of_increasing code1234 vertices1234 increasing1234

private theorem edgesChecked1234 : ((orderedEdges code1234) == edges1234) = true := Eq.refl true

private theorem adjRaw1234 : ((predecessorsFrom code1234 vertices1234 edges1234).toList == adj1234.toList) = true := Eq.refl true

private theorem adjChecked1234 : (letI := codeOrder code1234; indexedPredecessors code1234.graph) = adj1234 := by
  rw [← predecessorsFrom_eq, verticesChecked1234, beq_iff_eq.mp edgesChecked1234]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1234)

private theorem serial1234 : serialCode code1234 = [16, 290, 306, 562, 564] := Eq.refl [16, 290, 306, 562, 564]

private theorem decoded1234 : decodeKey 4 [16, 290, 306, 562, 564] = some code1234 := by
  rw [← serial1234]
  exact decodeKey_serial code1234 (by decide) (by decide +kernel)

private def code1235 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 3, 3].get⟩

private def adj1235 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3, 6], [5, 8, 11], [1, 5], [7, 10, 13], [2, 3], [1, 7], [4, 6], [2, 9], [8, 10], [4, 9], [2, 12], [11, 13], [4, 12]]

private def witness1235 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (4, 2), (1, 1), (4, 1), (5, 3), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 2), (4, 1), (0, 1), (5, 3), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 3), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (5, 2), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (5, 3), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1235 : Vector Nat 14 := #v[0, 124, 139, 88, 139, 98, 88, 98, 58, 49, 58, 58, 49, 58]

private theorem bfs1235 : bfsCheck 14 (adjData adj1235) (witnessData witness1235) = true := Eq.refl true

private theorem scores1235 : scoresCheck 14 6 (witnessData witness1235) scaled1235.toList = true := Eq.refl true

private theorem margin1235 : marginCheck 14 (adjData adj1235) scaled1235.toList = true := Eq.refl true

private def vertices1235 : Vector code1235.Vertex 14 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1235.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1235.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1235.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1235.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1235.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1235.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1235.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1235.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1235.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1235.extra 4))⟩]

private def edges1235 : List (code1235.Vertex × code1235.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1235.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1235.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1235.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1235.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1235.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1235.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1235.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1235.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1235.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1235.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1235.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1235.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1235.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1235.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1235.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1235.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1235.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1235.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1235.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1235.extra 4))⟩, Sum.inl 3)]

private theorem increasing1235 : MostafaCompact.increasing (vertices1235.toList.map (vertexKey code1235)) = true := Eq.refl true

private theorem verticesChecked1235 : (letI := codeOrder code1235; vertexVector code1235.Vertex) = vertices1235 :=
  vertexVector_of_increasing code1235 vertices1235 increasing1235

private theorem edgesChecked1235 : ((orderedEdges code1235) == edges1235) = true := Eq.refl true

private theorem adjRaw1235 : ((predecessorsFrom code1235 vertices1235 edges1235).toList == adj1235.toList) = true := Eq.refl true

private theorem adjChecked1235 : (letI := codeOrder code1235; indexedPredecessors code1235.graph) = adj1235 := by
  rw [← predecessorsFrom_eq, verticesChecked1235, beq_iff_eq.mp edgesChecked1235]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1235)

private theorem serial1235 : serialCode code1235 = [16, 290, 306, 563, 563] := Eq.refl [16, 290, 306, 563, 563]

private theorem decoded1235 : decodeKey 4 [16, 290, 306, 563, 563] = some code1235 := by
  rw [← serial1235]
  exact decodeKey_serial code1235 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1224).take 12 = [[16, 289, 308, 562, 563], [16, 289, 309, 560, 564], [16, 289, 309, 561, 563], [16, 289, 309, 562, 562], [16, 289, 310, 560, 563], [16, 289, 310, 561, 562], [16, 289, 311, 560, 562], [16, 289, 311, 561, 561], [16, 290, 306, 560, 566], [16, 290, 306, 561, 565], [16, 290, 306, 562, 564], [16, 290, 306, 563, 563]] :=
  Eq.refl [[16, 289, 308, 562, 563], [16, 289, 309, 560, 564], [16, 289, 309, 561, 563], [16, 289, 309, 562, 562], [16, 289, 310, 560, 563], [16, 289, 310, 561, 562], [16, 289, 311, 560, 562], [16, 289, 311, 561, 561], [16, 290, 306, 560, 566], [16, 290, 306, 561, 565], [16, 290, 306, 562, 564], [16, 290, 306, 563, 563]]

theorem slice1224 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1224 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1224 (MostafaFinal.strict_of_compact code1224 adj1224 witness1224
    scaled1224 2 adjChecked1224.symm bfs1224 scores1224 margin1224)
  (scoresOn_cons decoded1225 (MostafaFinal.strict_of_compact code1225 adj1225 witness1225
    scaled1225 2 adjChecked1225.symm bfs1225 scores1225 margin1225)
  (scoresOn_cons decoded1226 (MostafaFinal.strict_of_compact code1226 adj1226 witness1226
    scaled1226 6 adjChecked1226.symm bfs1226 scores1226 margin1226)
  (scoresOn_cons decoded1227 (MostafaFinal.strict_of_compact code1227 adj1227 witness1227
    scaled1227 2 adjChecked1227.symm bfs1227 scores1227 margin1227)
  (scoresOn_cons decoded1228 (MostafaFinal.strict_of_compact code1228 adj1228 witness1228
    scaled1228 2 adjChecked1228.symm bfs1228 scores1228 margin1228)
  (scoresOn_cons decoded1229 (MostafaFinal.strict_of_compact code1229 adj1229 witness1229
    scaled1229 2 adjChecked1229.symm bfs1229 scores1229 margin1229)
  (scoresOn_cons decoded1230 (MostafaFinal.strict_of_compact code1230 adj1230 witness1230
    scaled1230 2 adjChecked1230.symm bfs1230 scores1230 margin1230)
  (scoresOn_cons decoded1231 (MostafaFinal.strict_of_compact code1231 adj1231 witness1231
    scaled1231 6 adjChecked1231.symm bfs1231 scores1231 margin1231)
  (scoresOn_cons decoded1232 (MostafaFinal.strict_of_compact code1232 adj1232 witness1232
    scaled1232 2 adjChecked1232.symm bfs1232 scores1232 margin1232)
  (scoresOn_cons decoded1233 (MostafaFinal.strict_of_compact code1233 adj1233 witness1233
    scaled1233 6 adjChecked1233.symm bfs1233 scores1233 margin1233)
  (scoresOn_cons decoded1234 (MostafaFinal.strict_of_compact code1234 adj1234 witness1234
    scaled1234 2 adjChecked1234.symm bfs1234 scores1234 margin1234)
  (scoresOn_cons decoded1235 (MostafaFinal.strict_of_compact code1235 adj1235 witness1235
    scaled1235 6 adjChecked1235.symm bfs1235 scores1235 margin1235)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1224N12
