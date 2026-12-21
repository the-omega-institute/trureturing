/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1284N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1284 through 1295. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1284N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1284 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 1, 6].get⟩

private def adj1284 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 8], [2, 3], [6, 7, 13], [2, 5], [3, 5], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1284 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1284 : Vector Nat 14 := #v[0, 24, 52, 50, 30, 50, 30, 18, 32, 22, 14, 14, 22, 32]

private theorem bfs1284 : bfsCheck 14 (adjData adj1284) (witnessData witness1284) = true := Eq.refl true

private theorem scores1284 : scoresCheck 14 2 (witnessData witness1284) scaled1284.toList = true := Eq.refl true

private theorem margin1284 : marginCheck 14 (adjData adj1284) scaled1284.toList = true := Eq.refl true

private def vertices1284 : Vector code1284.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1284.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1284.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1284.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1284.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1284.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1284.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1284.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1284.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1284.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1284.extra 4))⟩]

private def edges1284 : List (code1284.Vertex × code1284.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1284.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1284.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1284.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1284.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1284.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1284.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1284.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1284.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1284.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1284.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1284.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1284.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1284.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1284.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1284.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1284.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1284.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1284.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1284.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1284.extra 4))⟩, Sum.inl 3)]

private theorem increasing1284 : MostafaCompact.increasing (vertices1284.toList.map (vertexKey code1284)) = true := Eq.refl true

private theorem verticesChecked1284 : (letI := codeOrder code1284; vertexVector code1284.Vertex) = vertices1284 :=
  vertexVector_of_increasing code1284 vertices1284 increasing1284

private theorem edgesChecked1284 : ((orderedEdges code1284) == edges1284) = true := Eq.refl true

private theorem adjRaw1284 : ((predecessorsFrom code1284 vertices1284 edges1284).toList == adj1284.toList) = true := Eq.refl true

private theorem adjChecked1284 : (letI := codeOrder code1284; indexedPredecessors code1284.graph) = adj1284 := by
  rw [← predecessorsFrom_eq, verticesChecked1284, beq_iff_eq.mp edgesChecked1284]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1284)

private theorem serial1284 : serialCode code1284 = [17, 289, 305, 561, 566] := Eq.refl [17, 289, 305, 561, 566]

private theorem decoded1284 : decodeKey 4 [17, 289, 305, 561, 566] = some code1284 := by
  rw [← serial1284]
  exact decodeKey_serial code1284 (by decide) (by decide +kernel)

private def code1285 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 2, 5].get⟩

private def adj1285 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 8, 13], [2, 5], [3, 8], [5, 7], [3, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1285 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1285 : Vector Nat 14 := #v[0, 24, 56, 47, 32, 47, 32, 14, 14, 27, 18, 14, 18, 27]

private theorem bfs1285 : bfsCheck 14 (adjData adj1285) (witnessData witness1285) = true := Eq.refl true

private theorem scores1285 : scoresCheck 14 2 (witnessData witness1285) scaled1285.toList = true := Eq.refl true

private theorem margin1285 : marginCheck 14 (adjData adj1285) scaled1285.toList = true := Eq.refl true

private def vertices1285 : Vector code1285.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1285.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1285.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1285.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1285.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1285.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1285.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1285.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1285.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1285.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1285.extra 4))⟩]

private def edges1285 : List (code1285.Vertex × code1285.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1285.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1285.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1285.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1285.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1285.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1285.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1285.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1285.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1285.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1285.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1285.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1285.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1285.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1285.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1285.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1285.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1285.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1285.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1285.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1285.extra 4))⟩, Sum.inl 3)]

private theorem increasing1285 : MostafaCompact.increasing (vertices1285.toList.map (vertexKey code1285)) = true := Eq.refl true

private theorem verticesChecked1285 : (letI := codeOrder code1285; vertexVector code1285.Vertex) = vertices1285 :=
  vertexVector_of_increasing code1285 vertices1285 increasing1285

private theorem edgesChecked1285 : ((orderedEdges code1285) == edges1285) = true := Eq.refl true

private theorem adjRaw1285 : ((predecessorsFrom code1285 vertices1285 edges1285).toList == adj1285.toList) = true := Eq.refl true

private theorem adjChecked1285 : (letI := codeOrder code1285; indexedPredecessors code1285.graph) = adj1285 := by
  rw [← predecessorsFrom_eq, verticesChecked1285, beq_iff_eq.mp edgesChecked1285]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1285)

private theorem serial1285 : serialCode code1285 = [17, 289, 305, 562, 565] := Eq.refl [17, 289, 305, 562, 565]

private theorem decoded1285 : decodeKey 4 [17, 289, 305, 562, 565] = some code1285 := by
  rw [← serial1285]
  exact decodeKey_serial code1285 (by decide) (by decide +kernel)

private def code1286 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 1, 3, 4].get⟩

private def adj1286 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 10], [2, 3], [6, 9, 13], [2, 5], [3, 8], [7, 9], [5, 8], [3, 11], [10, 12], [11, 13], [5, 12]]

private def witness1286 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1286 : Vector Nat 14 := #v[0, 24, 57, 47, 33, 47, 33, 17, 13, 17, 22, 14, 14, 22]

private theorem bfs1286 : bfsCheck 14 (adjData adj1286) (witnessData witness1286) = true := Eq.refl true

private theorem scores1286 : scoresCheck 14 2 (witnessData witness1286) scaled1286.toList = true := Eq.refl true

private theorem margin1286 : marginCheck 14 (adjData adj1286) scaled1286.toList = true := Eq.refl true

private def vertices1286 : Vector code1286.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1286.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1286.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1286.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1286.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1286.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1286.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1286.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1286.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1286.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1286.extra 4))⟩]

private def edges1286 : List (code1286.Vertex × code1286.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1286.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1286.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1286.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1286.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1286.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1286.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1286.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1286.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1286.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1286.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1286.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1286.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1286.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1286.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1286.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1286.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1286.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1286.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1286.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1286.extra 4))⟩, Sum.inl 3)]

private theorem increasing1286 : MostafaCompact.increasing (vertices1286.toList.map (vertexKey code1286)) = true := Eq.refl true

private theorem verticesChecked1286 : (letI := codeOrder code1286; vertexVector code1286.Vertex) = vertices1286 :=
  vertexVector_of_increasing code1286 vertices1286 increasing1286

private theorem edgesChecked1286 : ((orderedEdges code1286) == edges1286) = true := Eq.refl true

private theorem adjRaw1286 : ((predecessorsFrom code1286 vertices1286 edges1286).toList == adj1286.toList) = true := Eq.refl true

private theorem adjChecked1286 : (letI := codeOrder code1286; indexedPredecessors code1286.graph) = adj1286 := by
  rw [← predecessorsFrom_eq, verticesChecked1286, beq_iff_eq.mp edgesChecked1286]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1286)

private theorem serial1286 : serialCode code1286 = [17, 289, 305, 563, 564] := Eq.refl [17, 289, 305, 563, 564]

private theorem decoded1286 : decodeKey 4 [17, 289, 305, 563, 564] = some code1286 := by
  rw [← serial1286]
  exact decodeKey_serial code1286 (by decide) (by decide +kernel)

private def code1287 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 0, 6].get⟩

private def adj1287 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 7, 13], [2, 7], [5, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1287 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (6, 3), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 3), (7, 3), (6, 3), (4, 2), (5, 2), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1287 : Vector Nat 14 := #v[0, 72, 152, 196, 122, 166, 54, 70, 103, 67, 36, 32, 59, 95]

private theorem bfs1287 : bfsCheck 14 (adjData adj1287) (witnessData witness1287) = true := Eq.refl true

private theorem scores1287 : scoresCheck 14 6 (witnessData witness1287) scaled1287.toList = true := Eq.refl true

private theorem margin1287 : marginCheck 14 (adjData adj1287) scaled1287.toList = true := Eq.refl true

private def vertices1287 : Vector code1287.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1287.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1287.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1287.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1287.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1287.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1287.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1287.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1287.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1287.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1287.extra 4))⟩]

private def edges1287 : List (code1287.Vertex × code1287.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1287.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1287.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1287.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1287.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1287.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1287.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1287.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1287.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1287.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1287.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1287.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1287.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1287.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1287.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1287.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1287.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1287.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1287.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1287.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1287.extra 4))⟩, Sum.inl 3)]

private theorem increasing1287 : MostafaCompact.increasing (vertices1287.toList.map (vertexKey code1287)) = true := Eq.refl true

private theorem verticesChecked1287 : (letI := codeOrder code1287; vertexVector code1287.Vertex) = vertices1287 :=
  vertexVector_of_increasing code1287 vertices1287 increasing1287

private theorem edgesChecked1287 : ((orderedEdges code1287) == edges1287) = true := Eq.refl true

private theorem adjRaw1287 : ((predecessorsFrom code1287 vertices1287 edges1287).toList == adj1287.toList) = true := Eq.refl true

private theorem adjChecked1287 : (letI := codeOrder code1287; indexedPredecessors code1287.graph) = adj1287 := by
  rw [← predecessorsFrom_eq, verticesChecked1287, beq_iff_eq.mp edgesChecked1287]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1287)

private theorem serial1287 : serialCode code1287 = [17, 289, 306, 560, 566] := Eq.refl [17, 289, 306, 560, 566]

private theorem decoded1287 : decodeKey 4 [17, 289, 306, 560, 566] = some code1287 := by
  rw [← serial1287]
  exact decodeKey_serial code1287 (by decide) (by decide +kernel)

private def code1288 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 1, 5].get⟩

private def adj1288 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [7, 8, 13], [2, 7], [5, 6], [3, 5], [3, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1288 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 2), (5, 2), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1288 : Vector Nat 14 := #v[0, 24, 54, 54, 36, 46, 26, 28, 19, 29, 18, 11, 14, 25]

private theorem bfs1288 : bfsCheck 14 (adjData adj1288) (witnessData witness1288) = true := Eq.refl true

private theorem scores1288 : scoresCheck 14 2 (witnessData witness1288) scaled1288.toList = true := Eq.refl true

private theorem margin1288 : marginCheck 14 (adjData adj1288) scaled1288.toList = true := Eq.refl true

private def vertices1288 : Vector code1288.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1288.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1288.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1288.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1288.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1288.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1288.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1288.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1288.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1288.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1288.extra 4))⟩]

private def edges1288 : List (code1288.Vertex × code1288.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1288.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1288.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1288.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1288.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1288.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1288.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1288.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1288.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1288.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1288.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1288.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1288.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1288.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1288.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1288.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1288.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1288.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1288.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1288.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1288.extra 4))⟩, Sum.inl 3)]

private theorem increasing1288 : MostafaCompact.increasing (vertices1288.toList.map (vertexKey code1288)) = true := Eq.refl true

private theorem verticesChecked1288 : (letI := codeOrder code1288; vertexVector code1288.Vertex) = vertices1288 :=
  vertexVector_of_increasing code1288 vertices1288 increasing1288

private theorem edgesChecked1288 : ((orderedEdges code1288) == edges1288) = true := Eq.refl true

private theorem adjRaw1288 : ((predecessorsFrom code1288 vertices1288 edges1288).toList == adj1288.toList) = true := Eq.refl true

private theorem adjChecked1288 : (letI := codeOrder code1288; indexedPredecessors code1288.graph) = adj1288 := by
  rw [← predecessorsFrom_eq, verticesChecked1288, beq_iff_eq.mp edgesChecked1288]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1288)

private theorem serial1288 : serialCode code1288 = [17, 289, 306, 561, 565] := Eq.refl [17, 289, 306, 561, 565]

private theorem decoded1288 : decodeKey 4 [17, 289, 306, 561, 565] = some code1288 := by
  rw [← serial1288]
  exact decodeKey_serial code1288 (by decide) (by decide +kernel)

private def code1289 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 2, 4].get⟩

private def adj1289 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 10], [2, 3], [7, 9, 13], [2, 7], [5, 6], [3, 9], [5, 8], [3, 11], [10, 12], [11, 13], [5, 12]]

private def witness1289 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 3), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (5, 3), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1289 : Vector Nat 14 := #v[0, 72, 172, 152, 113, 128, 88, 89, 52, 46, 71, 46, 40, 59]

private theorem bfs1289 : bfsCheck 14 (adjData adj1289) (witnessData witness1289) = true := Eq.refl true

private theorem scores1289 : scoresCheck 14 6 (witnessData witness1289) scaled1289.toList = true := Eq.refl true

private theorem margin1289 : marginCheck 14 (adjData adj1289) scaled1289.toList = true := Eq.refl true

private def vertices1289 : Vector code1289.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1289.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1289.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1289.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1289.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1289.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1289.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1289.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1289.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1289.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1289.extra 4))⟩]

private def edges1289 : List (code1289.Vertex × code1289.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1289.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1289.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1289.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1289.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1289.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1289.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1289.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1289.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1289.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1289.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1289.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1289.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1289.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1289.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1289.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1289.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1289.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1289.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1289.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1289.extra 4))⟩, Sum.inl 3)]

private theorem increasing1289 : MostafaCompact.increasing (vertices1289.toList.map (vertexKey code1289)) = true := Eq.refl true

private theorem verticesChecked1289 : (letI := codeOrder code1289; vertexVector code1289.Vertex) = vertices1289 :=
  vertexVector_of_increasing code1289 vertices1289 increasing1289

private theorem edgesChecked1289 : ((orderedEdges code1289) == edges1289) = true := Eq.refl true

private theorem adjRaw1289 : ((predecessorsFrom code1289 vertices1289 edges1289).toList == adj1289.toList) = true := Eq.refl true

private theorem adjChecked1289 : (letI := codeOrder code1289; indexedPredecessors code1289.graph) = adj1289 := by
  rw [← predecessorsFrom_eq, verticesChecked1289, beq_iff_eq.mp edgesChecked1289]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1289)

private theorem serial1289 : serialCode code1289 = [17, 289, 306, 562, 564] := Eq.refl [17, 289, 306, 562, 564]

private theorem decoded1289 : decodeKey 4 [17, 289, 306, 562, 564] = some code1289 := by
  rw [← serial1289]
  exact decodeKey_serial code1289 (by decide) (by decide +kernel)

private def code1290 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 3, 3].get⟩

private def adj1290 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 11], [2, 3], [7, 10, 13], [2, 7], [5, 6], [3, 9], [8, 10], [5, 9], [3, 12], [11, 13], [5, 12]]

private def witness1290 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1290 : Vector Nat 14 := #v[0, 24, 58, 49, 38, 41, 30, 30, 19, 13, 15, 19, 13, 15]

private theorem bfs1290 : bfsCheck 14 (adjData adj1290) (witnessData witness1290) = true := Eq.refl true

private theorem scores1290 : scoresCheck 14 2 (witnessData witness1290) scaled1290.toList = true := Eq.refl true

private theorem margin1290 : marginCheck 14 (adjData adj1290) scaled1290.toList = true := Eq.refl true

private def vertices1290 : Vector code1290.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1290.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1290.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1290.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1290.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1290.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1290.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1290.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1290.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1290.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1290.extra 4))⟩]

private def edges1290 : List (code1290.Vertex × code1290.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1290.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1290.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1290.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1290.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1290.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1290.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1290.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1290.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1290.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1290.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1290.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1290.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1290.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1290.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1290.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1290.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1290.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1290.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1290.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1290.extra 4))⟩, Sum.inl 3)]

private theorem increasing1290 : MostafaCompact.increasing (vertices1290.toList.map (vertexKey code1290)) = true := Eq.refl true

private theorem verticesChecked1290 : (letI := codeOrder code1290; vertexVector code1290.Vertex) = vertices1290 :=
  vertexVector_of_increasing code1290 vertices1290 increasing1290

private theorem edgesChecked1290 : ((orderedEdges code1290) == edges1290) = true := Eq.refl true

private theorem adjRaw1290 : ((predecessorsFrom code1290 vertices1290 edges1290).toList == adj1290.toList) = true := Eq.refl true

private theorem adjChecked1290 : (letI := codeOrder code1290; indexedPredecessors code1290.graph) = adj1290 := by
  rw [← predecessorsFrom_eq, verticesChecked1290, beq_iff_eq.mp edgesChecked1290]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1290)

private theorem serial1290 : serialCode code1290 = [17, 289, 306, 563, 563] := Eq.refl [17, 289, 306, 563, 563]

private theorem decoded1290 : decodeKey 4 [17, 289, 306, 563, 563] = some code1290 := by
  rw [← serial1290]
  exact decodeKey_serial code1290 (by decide) (by decide +kernel)

private def code1291 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 0, 5].get⟩

private def adj1291 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 8, 13], [2, 7], [6, 8], [5, 7], [3, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1291 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1291 : Vector Nat 14 := #v[0, 24, 55, 69, 49, 53, 14, 15, 21, 29, 15, 6, 11, 25]

private theorem bfs1291 : bfsCheck 14 (adjData adj1291) (witnessData witness1291) = true := Eq.refl true

private theorem scores1291 : scoresCheck 14 2 (witnessData witness1291) scaled1291.toList = true := Eq.refl true

private theorem margin1291 : marginCheck 14 (adjData adj1291) scaled1291.toList = true := Eq.refl true

private def vertices1291 : Vector code1291.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1291.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1291.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1291.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1291.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1291.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1291.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1291.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1291.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1291.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1291.extra 4))⟩]

private def edges1291 : List (code1291.Vertex × code1291.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1291.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1291.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1291.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1291.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1291.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1291.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1291.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1291.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1291.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1291.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1291.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1291.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1291.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1291.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1291.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1291.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1291.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1291.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1291.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1291.extra 4))⟩, Sum.inl 3)]

private theorem increasing1291 : MostafaCompact.increasing (vertices1291.toList.map (vertexKey code1291)) = true := Eq.refl true

private theorem verticesChecked1291 : (letI := codeOrder code1291; vertexVector code1291.Vertex) = vertices1291 :=
  vertexVector_of_increasing code1291 vertices1291 increasing1291

private theorem edgesChecked1291 : ((orderedEdges code1291) == edges1291) = true := Eq.refl true

private theorem adjRaw1291 : ((predecessorsFrom code1291 vertices1291 edges1291).toList == adj1291.toList) = true := Eq.refl true

private theorem adjChecked1291 : (letI := codeOrder code1291; indexedPredecessors code1291.graph) = adj1291 := by
  rw [← predecessorsFrom_eq, verticesChecked1291, beq_iff_eq.mp edgesChecked1291]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1291)

private theorem serial1291 : serialCode code1291 = [17, 289, 307, 560, 565] := Eq.refl [17, 289, 307, 560, 565]

private theorem decoded1291 : decodeKey 4 [17, 289, 307, 560, 565] = some code1291 := by
  rw [← serial1291]
  exact decodeKey_serial code1291 (by decide) (by decide +kernel)

private def code1292 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 1, 4].get⟩

private def adj1292 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 10], [2, 3], [8, 9, 13], [2, 7], [6, 8], [5, 7], [3, 5], [3, 11], [10, 12], [11, 13], [5, 12]]

private def witness1292 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1292 : Vector Nat 14 := #v[0, 24, 58, 58, 45, 42, 23, 22, 25, 23, 24, 14, 10, 16]

private theorem bfs1292 : bfsCheck 14 (adjData adj1292) (witnessData witness1292) = true := Eq.refl true

private theorem scores1292 : scoresCheck 14 2 (witnessData witness1292) scaled1292.toList = true := Eq.refl true

private theorem margin1292 : marginCheck 14 (adjData adj1292) scaled1292.toList = true := Eq.refl true

private def vertices1292 : Vector code1292.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1292.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1292.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1292.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1292.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1292.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1292.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1292.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1292.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1292.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1292.extra 4))⟩]

private def edges1292 : List (code1292.Vertex × code1292.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1292.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1292.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1292.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1292.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1292.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1292.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1292.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1292.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1292.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1292.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1292.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1292.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1292.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1292.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1292.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1292.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1292.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1292.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1292.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1292.extra 4))⟩, Sum.inl 3)]

private theorem increasing1292 : MostafaCompact.increasing (vertices1292.toList.map (vertexKey code1292)) = true := Eq.refl true

private theorem verticesChecked1292 : (letI := codeOrder code1292; vertexVector code1292.Vertex) = vertices1292 :=
  vertexVector_of_increasing code1292 vertices1292 increasing1292

private theorem edgesChecked1292 : ((orderedEdges code1292) == edges1292) = true := Eq.refl true

private theorem adjRaw1292 : ((predecessorsFrom code1292 vertices1292 edges1292).toList == adj1292.toList) = true := Eq.refl true

private theorem adjChecked1292 : (letI := codeOrder code1292; indexedPredecessors code1292.graph) = adj1292 := by
  rw [← predecessorsFrom_eq, verticesChecked1292, beq_iff_eq.mp edgesChecked1292]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1292)

private theorem serial1292 : serialCode code1292 = [17, 289, 307, 561, 564] := Eq.refl [17, 289, 307, 561, 564]

private theorem decoded1292 : decodeKey 4 [17, 289, 307, 561, 564] = some code1292 := by
  rw [← serial1292]
  exact decodeKey_serial code1292 (by decide) (by decide +kernel)

private def code1293 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 2, 3].get⟩

private def adj1293 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 11], [2, 3], [8, 10, 13], [2, 7], [6, 8], [5, 7], [3, 10], [5, 9], [3, 12], [11, 13], [5, 12]]

private def witness1293 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1293 : Vector Nat 14 := #v[0, 24, 60, 51, 43, 35, 28, 26, 27, 18, 14, 20, 14, 14]

private theorem bfs1293 : bfsCheck 14 (adjData adj1293) (witnessData witness1293) = true := Eq.refl true

private theorem scores1293 : scoresCheck 14 2 (witnessData witness1293) scaled1293.toList = true := Eq.refl true

private theorem margin1293 : marginCheck 14 (adjData adj1293) scaled1293.toList = true := Eq.refl true

private def vertices1293 : Vector code1293.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1293.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1293.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1293.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1293.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1293.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1293.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1293.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1293.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1293.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1293.extra 4))⟩]

private def edges1293 : List (code1293.Vertex × code1293.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1293.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1293.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1293.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1293.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1293.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1293.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1293.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1293.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1293.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1293.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1293.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1293.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1293.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1293.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1293.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1293.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1293.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1293.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1293.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1293.extra 4))⟩, Sum.inl 3)]

private theorem increasing1293 : MostafaCompact.increasing (vertices1293.toList.map (vertexKey code1293)) = true := Eq.refl true

private theorem verticesChecked1293 : (letI := codeOrder code1293; vertexVector code1293.Vertex) = vertices1293 :=
  vertexVector_of_increasing code1293 vertices1293 increasing1293

private theorem edgesChecked1293 : ((orderedEdges code1293) == edges1293) = true := Eq.refl true

private theorem adjRaw1293 : ((predecessorsFrom code1293 vertices1293 edges1293).toList == adj1293.toList) = true := Eq.refl true

private theorem adjChecked1293 : (letI := codeOrder code1293; indexedPredecessors code1293.graph) = adj1293 := by
  rw [← predecessorsFrom_eq, verticesChecked1293, beq_iff_eq.mp edgesChecked1293]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1293)

private theorem serial1293 : serialCode code1293 = [17, 289, 307, 562, 563] := Eq.refl [17, 289, 307, 562, 563]

private theorem decoded1293 : decodeKey 4 [17, 289, 307, 562, 563] = some code1293 := by
  rw [← serial1293]
  exact decodeKey_serial code1293 (by decide) (by decide +kernel)

private def code1294 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 0, 4].get⟩

private def adj1294 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 10], [2, 3], [3, 9, 13], [2, 7], [6, 8], [7, 9], [5, 8], [3, 11], [10, 12], [11, 13], [5, 12]]

private def witness1294 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 1), (6, 3), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1294 : Vector Nat 14 := #v[0, 72, 183, 200, 153, 158, 62, 50, 57, 75, 66, 26, 20, 54]

private theorem bfs1294 : bfsCheck 14 (adjData adj1294) (witnessData witness1294) = true := Eq.refl true

private theorem scores1294 : scoresCheck 14 6 (witnessData witness1294) scaled1294.toList = true := Eq.refl true

private theorem margin1294 : marginCheck 14 (adjData adj1294) scaled1294.toList = true := Eq.refl true

private def vertices1294 : Vector code1294.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1294.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1294.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1294.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1294.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1294.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1294.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1294.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1294.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1294.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1294.extra 4))⟩]

private def edges1294 : List (code1294.Vertex × code1294.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1294.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1294.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1294.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1294.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1294.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1294.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1294.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1294.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1294.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1294.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1294.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1294.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1294.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1294.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1294.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1294.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1294.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1294.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1294.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1294.extra 4))⟩, Sum.inl 3)]

private theorem increasing1294 : MostafaCompact.increasing (vertices1294.toList.map (vertexKey code1294)) = true := Eq.refl true

private theorem verticesChecked1294 : (letI := codeOrder code1294; vertexVector code1294.Vertex) = vertices1294 :=
  vertexVector_of_increasing code1294 vertices1294 increasing1294

private theorem edgesChecked1294 : ((orderedEdges code1294) == edges1294) = true := Eq.refl true

private theorem adjRaw1294 : ((predecessorsFrom code1294 vertices1294 edges1294).toList == adj1294.toList) = true := Eq.refl true

private theorem adjChecked1294 : (letI := codeOrder code1294; indexedPredecessors code1294.graph) = adj1294 := by
  rw [← predecessorsFrom_eq, verticesChecked1294, beq_iff_eq.mp edgesChecked1294]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1294)

private theorem serial1294 : serialCode code1294 = [17, 289, 308, 560, 564] := Eq.refl [17, 289, 308, 560, 564]

private theorem decoded1294 : decodeKey 4 [17, 289, 308, 560, 564] = some code1294 := by
  rw [← serial1294]
  exact decodeKey_serial code1294 (by decide) (by decide +kernel)

private def code1295 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 1, 3].get⟩

private def adj1295 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 11], [2, 3], [9, 10, 13], [2, 7], [6, 8], [7, 9], [5, 8], [3, 5], [3, 12], [11, 13], [5, 12]]

private def witness1295 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 2), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1295 : Vector Nat 14 := #v[0, 24, 62, 56, 48, 38, 26, 22, 22, 24, 24, 18, 10, 12]

private theorem bfs1295 : bfsCheck 14 (adjData adj1295) (witnessData witness1295) = true := Eq.refl true

private theorem scores1295 : scoresCheck 14 2 (witnessData witness1295) scaled1295.toList = true := Eq.refl true

private theorem margin1295 : marginCheck 14 (adjData adj1295) scaled1295.toList = true := Eq.refl true

private def vertices1295 : Vector code1295.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1295.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1295.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1295.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1295.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1295.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1295.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1295.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1295.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1295.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1295.extra 4))⟩]

private def edges1295 : List (code1295.Vertex × code1295.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1295.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1295.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1295.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1295.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1295.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1295.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1295.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1295.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1295.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1295.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1295.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1295.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1295.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1295.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1295.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1295.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1295.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1295.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1295.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1295.extra 4))⟩, Sum.inl 3)]

private theorem increasing1295 : MostafaCompact.increasing (vertices1295.toList.map (vertexKey code1295)) = true := Eq.refl true

private theorem verticesChecked1295 : (letI := codeOrder code1295; vertexVector code1295.Vertex) = vertices1295 :=
  vertexVector_of_increasing code1295 vertices1295 increasing1295

private theorem edgesChecked1295 : ((orderedEdges code1295) == edges1295) = true := Eq.refl true

private theorem adjRaw1295 : ((predecessorsFrom code1295 vertices1295 edges1295).toList == adj1295.toList) = true := Eq.refl true

private theorem adjChecked1295 : (letI := codeOrder code1295; indexedPredecessors code1295.graph) = adj1295 := by
  rw [← predecessorsFrom_eq, verticesChecked1295, beq_iff_eq.mp edgesChecked1295]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1295)

private theorem serial1295 : serialCode code1295 = [17, 289, 308, 561, 563] := Eq.refl [17, 289, 308, 561, 563]

private theorem decoded1295 : decodeKey 4 [17, 289, 308, 561, 563] = some code1295 := by
  rw [← serial1295]
  exact decodeKey_serial code1295 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1284).take 12 = [[17, 289, 305, 561, 566], [17, 289, 305, 562, 565], [17, 289, 305, 563, 564], [17, 289, 306, 560, 566], [17, 289, 306, 561, 565], [17, 289, 306, 562, 564], [17, 289, 306, 563, 563], [17, 289, 307, 560, 565], [17, 289, 307, 561, 564], [17, 289, 307, 562, 563], [17, 289, 308, 560, 564], [17, 289, 308, 561, 563]] :=
  Eq.refl [[17, 289, 305, 561, 566], [17, 289, 305, 562, 565], [17, 289, 305, 563, 564], [17, 289, 306, 560, 566], [17, 289, 306, 561, 565], [17, 289, 306, 562, 564], [17, 289, 306, 563, 563], [17, 289, 307, 560, 565], [17, 289, 307, 561, 564], [17, 289, 307, 562, 563], [17, 289, 308, 560, 564], [17, 289, 308, 561, 563]]

theorem slice1284 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1284 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1284 (MostafaFinal.strict_of_compact code1284 adj1284 witness1284
    scaled1284 2 adjChecked1284.symm bfs1284 scores1284 margin1284)
  (scoresOn_cons decoded1285 (MostafaFinal.strict_of_compact code1285 adj1285 witness1285
    scaled1285 2 adjChecked1285.symm bfs1285 scores1285 margin1285)
  (scoresOn_cons decoded1286 (MostafaFinal.strict_of_compact code1286 adj1286 witness1286
    scaled1286 2 adjChecked1286.symm bfs1286 scores1286 margin1286)
  (scoresOn_cons decoded1287 (MostafaFinal.strict_of_compact code1287 adj1287 witness1287
    scaled1287 6 adjChecked1287.symm bfs1287 scores1287 margin1287)
  (scoresOn_cons decoded1288 (MostafaFinal.strict_of_compact code1288 adj1288 witness1288
    scaled1288 2 adjChecked1288.symm bfs1288 scores1288 margin1288)
  (scoresOn_cons decoded1289 (MostafaFinal.strict_of_compact code1289 adj1289 witness1289
    scaled1289 6 adjChecked1289.symm bfs1289 scores1289 margin1289)
  (scoresOn_cons decoded1290 (MostafaFinal.strict_of_compact code1290 adj1290 witness1290
    scaled1290 2 adjChecked1290.symm bfs1290 scores1290 margin1290)
  (scoresOn_cons decoded1291 (MostafaFinal.strict_of_compact code1291 adj1291 witness1291
    scaled1291 2 adjChecked1291.symm bfs1291 scores1291 margin1291)
  (scoresOn_cons decoded1292 (MostafaFinal.strict_of_compact code1292 adj1292 witness1292
    scaled1292 2 adjChecked1292.symm bfs1292 scores1292 margin1292)
  (scoresOn_cons decoded1293 (MostafaFinal.strict_of_compact code1293 adj1293 witness1293
    scaled1293 2 adjChecked1293.symm bfs1293 scores1293 margin1293)
  (scoresOn_cons decoded1294 (MostafaFinal.strict_of_compact code1294 adj1294 witness1294
    scaled1294 6 adjChecked1294.symm bfs1294 scores1294 margin1294)
  (scoresOn_cons decoded1295 (MostafaFinal.strict_of_compact code1295 adj1295 witness1295
    scaled1295 2 adjChecked1295.symm bfs1295 scores1295 margin1295)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1284N12
