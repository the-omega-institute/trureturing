/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1260N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1260 through 1271. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1260N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1260 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 0, 8].get⟩

private def adj1260 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 5, 13], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1260 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 2), (6, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 3), (7, 3), (6, 3), (5, 2), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1260 : Vector Nat 14 := #v[0, 72, 146, 190, 154, 42, 124, 100, 76, 54, 50, 68, 92, 116]

private theorem bfs1260 : bfsCheck 14 (adjData adj1260) (witnessData witness1260) = true := Eq.refl true

private theorem scores1260 : scoresCheck 14 6 (witnessData witness1260) scaled1260.toList = true := Eq.refl true

private theorem margin1260 : marginCheck 14 (adjData adj1260) scaled1260.toList = true := Eq.refl true

private def vertices1260 : Vector code1260.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1260.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1260.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1260.extra 4))⟩]

private def edges1260 : List (code1260.Vertex × code1260.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1260.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1260.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1260.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1260.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1260.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1260.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1260.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1260.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1260.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1260.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1260.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1260.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1260.extra 4))⟩, Sum.inl 3)]

private theorem increasing1260 : MostafaCompact.increasing (vertices1260.toList.map (vertexKey code1260)) = true := Eq.refl true

private theorem verticesChecked1260 : (letI := codeOrder code1260; vertexVector code1260.Vertex) = vertices1260 :=
  vertexVector_of_increasing code1260 vertices1260 increasing1260

private theorem edgesChecked1260 : ((orderedEdges code1260) == edges1260) = true := Eq.refl true

private theorem adjRaw1260 : ((predecessorsFrom code1260 vertices1260 edges1260).toList == adj1260.toList) = true := Eq.refl true

private theorem adjChecked1260 : (letI := codeOrder code1260; indexedPredecessors code1260.graph) = adj1260 := by
  rw [← predecessorsFrom_eq, verticesChecked1260, beq_iff_eq.mp edgesChecked1260]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1260)

private theorem serial1260 : serialCode code1260 = [17, 288, 305, 560, 568] := Eq.refl [17, 288, 305, 560, 568]

private theorem decoded1260 : decodeKey 4 [17, 288, 305, 560, 568] = some code1260 := by
  rw [← serial1260]
  exact decodeKey_serial code1260 (by decide) (by decide +kernel)

private def code1261 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 1, 7].get⟩

private def adj1261 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [5, 6, 13], [2, 4], [3, 4], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1261 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1261 : Vector Nat 14 := #v[0, 24, 52, 52, 44, 24, 16, 38, 30, 22, 16, 18, 26, 34]

private theorem bfs1261 : bfsCheck 14 (adjData adj1261) (witnessData witness1261) = true := Eq.refl true

private theorem scores1261 : scoresCheck 14 2 (witnessData witness1261) scaled1261.toList = true := Eq.refl true

private theorem margin1261 : marginCheck 14 (adjData adj1261) scaled1261.toList = true := Eq.refl true

private def vertices1261 : Vector code1261.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1261.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1261.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1261.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1261.extra 4))⟩]

private def edges1261 : List (code1261.Vertex × code1261.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1261.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1261.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1261.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1261.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1261.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1261.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1261.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1261.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1261.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1261.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1261.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1261.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1261.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1261.extra 4))⟩, Sum.inl 3)]

private theorem increasing1261 : MostafaCompact.increasing (vertices1261.toList.map (vertexKey code1261)) = true := Eq.refl true

private theorem verticesChecked1261 : (letI := codeOrder code1261; vertexVector code1261.Vertex) = vertices1261 :=
  vertexVector_of_increasing code1261 vertices1261 increasing1261

private theorem edgesChecked1261 : ((orderedEdges code1261) == edges1261) = true := Eq.refl true

private theorem adjRaw1261 : ((predecessorsFrom code1261 vertices1261 edges1261).toList == adj1261.toList) = true := Eq.refl true

private theorem adjChecked1261 : (letI := codeOrder code1261; indexedPredecessors code1261.graph) = adj1261 := by
  rw [← predecessorsFrom_eq, verticesChecked1261, beq_iff_eq.mp edgesChecked1261]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1261)

private theorem serial1261 : serialCode code1261 = [17, 288, 305, 561, 567] := Eq.refl [17, 288, 305, 561, 567]

private theorem decoded1261 : decodeKey 4 [17, 288, 305, 561, 567] = some code1261 := by
  rw [← serial1261]
  exact decodeKey_serial code1261 (by decide) (by decide +kernel)

private def code1262 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 2, 6].get⟩

private def adj1262 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 7, 13], [2, 4], [3, 7], [4, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1262 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 3), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1262 : Vector Nat 14 := #v[0, 72, 171, 158, 134, 87, 45, 39, 102, 76, 54, 48, 64, 90]

private theorem bfs1262 : bfsCheck 14 (adjData adj1262) (witnessData witness1262) = true := Eq.refl true

private theorem scores1262 : scoresCheck 14 6 (witnessData witness1262) scaled1262.toList = true := Eq.refl true

private theorem margin1262 : marginCheck 14 (adjData adj1262) scaled1262.toList = true := Eq.refl true

private def vertices1262 : Vector code1262.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1262.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1262.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1262.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1262.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1262.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1262.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1262.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1262.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1262.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1262.extra 4))⟩]

private def edges1262 : List (code1262.Vertex × code1262.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1262.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1262.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1262.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1262.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1262.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1262.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1262.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1262.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1262.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1262.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1262.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1262.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1262.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1262.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1262.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1262.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1262.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1262.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1262.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1262.extra 4))⟩, Sum.inl 3)]

private theorem increasing1262 : MostafaCompact.increasing (vertices1262.toList.map (vertexKey code1262)) = true := Eq.refl true

private theorem verticesChecked1262 : (letI := codeOrder code1262; vertexVector code1262.Vertex) = vertices1262 :=
  vertexVector_of_increasing code1262 vertices1262 increasing1262

private theorem edgesChecked1262 : ((orderedEdges code1262) == edges1262) = true := Eq.refl true

private theorem adjRaw1262 : ((predecessorsFrom code1262 vertices1262 edges1262).toList == adj1262.toList) = true := Eq.refl true

private theorem adjChecked1262 : (letI := codeOrder code1262; indexedPredecessors code1262.graph) = adj1262 := by
  rw [← predecessorsFrom_eq, verticesChecked1262, beq_iff_eq.mp edgesChecked1262]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1262)

private theorem serial1262 : serialCode code1262 = [17, 288, 305, 562, 566] := Eq.refl [17, 288, 305, 562, 566]

private theorem decoded1262 : decodeKey 4 [17, 288, 305, 562, 566] = some code1262 := by
  rw [← serial1262]
  exact decodeKey_serial code1262 (by decide) (by decide +kernel)

private def code1263 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 3, 5].get⟩

private def adj1263 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 9], [5, 8, 13], [2, 4], [3, 7], [6, 8], [4, 7], [3, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1263 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1263 : Vector Nat 14 := #v[0, 24, 58, 53, 45, 30, 18, 12, 14, 29, 20, 14, 16, 25]

private theorem bfs1263 : bfsCheck 14 (adjData adj1263) (witnessData witness1263) = true := Eq.refl true

private theorem scores1263 : scoresCheck 14 2 (witnessData witness1263) scaled1263.toList = true := Eq.refl true

private theorem margin1263 : marginCheck 14 (adjData adj1263) scaled1263.toList = true := Eq.refl true

private def vertices1263 : Vector code1263.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1263.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1263.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1263.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1263.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1263.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1263.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1263.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1263.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1263.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1263.extra 4))⟩]

private def edges1263 : List (code1263.Vertex × code1263.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1263.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1263.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1263.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1263.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1263.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1263.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1263.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1263.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1263.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1263.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1263.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1263.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1263.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1263.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1263.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1263.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1263.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1263.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1263.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1263.extra 4))⟩, Sum.inl 3)]

private theorem increasing1263 : MostafaCompact.increasing (vertices1263.toList.map (vertexKey code1263)) = true := Eq.refl true

private theorem verticesChecked1263 : (letI := codeOrder code1263; vertexVector code1263.Vertex) = vertices1263 :=
  vertexVector_of_increasing code1263 vertices1263 increasing1263

private theorem edgesChecked1263 : ((orderedEdges code1263) == edges1263) = true := Eq.refl true

private theorem adjRaw1263 : ((predecessorsFrom code1263 vertices1263 edges1263).toList == adj1263.toList) = true := Eq.refl true

private theorem adjChecked1263 : (letI := codeOrder code1263; indexedPredecessors code1263.graph) = adj1263 := by
  rw [← predecessorsFrom_eq, verticesChecked1263, beq_iff_eq.mp edgesChecked1263]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1263)

private theorem serial1263 : serialCode code1263 = [17, 288, 305, 563, 565] := Eq.refl [17, 288, 305, 563, 565]

private theorem decoded1263 : decodeKey 4 [17, 288, 305, 563, 565] = some code1263 := by
  rw [← serial1263]
  exact decodeKey_serial code1263 (by decide) (by decide +kernel)

private def code1264 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 4, 4].get⟩

private def adj1264 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 10], [5, 9, 13], [2, 4], [3, 7], [6, 8], [7, 9], [4, 8], [3, 11], [10, 12], [11, 13], [4, 12]]

private def witness1264 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1264 : Vector Nat 14 := #v[0, 72, 178, 164, 140, 94, 71, 46, 40, 59, 71, 46, 40, 59]

private theorem bfs1264 : bfsCheck 14 (adjData adj1264) (witnessData witness1264) = true := Eq.refl true

private theorem scores1264 : scoresCheck 14 6 (witnessData witness1264) scaled1264.toList = true := Eq.refl true

private theorem margin1264 : marginCheck 14 (adjData adj1264) scaled1264.toList = true := Eq.refl true

private def vertices1264 : Vector code1264.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1264.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1264.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1264.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1264.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1264.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1264.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1264.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1264.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1264.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1264.extra 4))⟩]

private def edges1264 : List (code1264.Vertex × code1264.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1264.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1264.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1264.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1264.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1264.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1264.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1264.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1264.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1264.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1264.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1264.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1264.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1264.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1264.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1264.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1264.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1264.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1264.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1264.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1264.extra 4))⟩, Sum.inl 3)]

private theorem increasing1264 : MostafaCompact.increasing (vertices1264.toList.map (vertexKey code1264)) = true := Eq.refl true

private theorem verticesChecked1264 : (letI := codeOrder code1264; vertexVector code1264.Vertex) = vertices1264 :=
  vertexVector_of_increasing code1264 vertices1264 increasing1264

private theorem edgesChecked1264 : ((orderedEdges code1264) == edges1264) = true := Eq.refl true

private theorem adjRaw1264 : ((predecessorsFrom code1264 vertices1264 edges1264).toList == adj1264.toList) = true := Eq.refl true

private theorem adjChecked1264 : (letI := codeOrder code1264; indexedPredecessors code1264.graph) = adj1264 := by
  rw [← predecessorsFrom_eq, verticesChecked1264, beq_iff_eq.mp edgesChecked1264]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1264)

private theorem serial1264 : serialCode code1264 = [17, 288, 305, 564, 564] := Eq.refl [17, 288, 305, 564, 564]

private theorem decoded1264 : decodeKey 4 [17, 288, 305, 564, 564] = some code1264 := by
  rw [← serial1264]
  exact decodeKey_serial code1264 (by decide) (by decide +kernel)

private def code1265 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 0, 7].get⟩

private def adj1265 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 6, 13], [2, 6], [4, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1265 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (4, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1265 : Vector Nat 14 := #v[0, 24, 53, 73, 53, 6, 9, 39, 29, 19, 12, 15, 25, 35]

private theorem bfs1265 : bfsCheck 14 (adjData adj1265) (witnessData witness1265) = true := Eq.refl true

private theorem scores1265 : scoresCheck 14 2 (witnessData witness1265) scaled1265.toList = true := Eq.refl true

private theorem margin1265 : marginCheck 14 (adjData adj1265) scaled1265.toList = true := Eq.refl true

private def vertices1265 : Vector code1265.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1265.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1265.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1265.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1265.extra 4))⟩]

private def edges1265 : List (code1265.Vertex × code1265.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1265.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1265.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1265.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1265.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1265.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1265.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1265.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1265.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1265.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1265.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1265.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1265.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1265.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1265.extra 4))⟩, Sum.inl 3)]

private theorem increasing1265 : MostafaCompact.increasing (vertices1265.toList.map (vertexKey code1265)) = true := Eq.refl true

private theorem verticesChecked1265 : (letI := codeOrder code1265; vertexVector code1265.Vertex) = vertices1265 :=
  vertexVector_of_increasing code1265 vertices1265 increasing1265

private theorem edgesChecked1265 : ((orderedEdges code1265) == edges1265) = true := Eq.refl true

private theorem adjRaw1265 : ((predecessorsFrom code1265 vertices1265 edges1265).toList == adj1265.toList) = true := Eq.refl true

private theorem adjChecked1265 : (letI := codeOrder code1265; indexedPredecessors code1265.graph) = adj1265 := by
  rw [← predecessorsFrom_eq, verticesChecked1265, beq_iff_eq.mp edgesChecked1265]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1265)

private theorem serial1265 : serialCode code1265 = [17, 288, 306, 560, 567] := Eq.refl [17, 288, 306, 560, 567]

private theorem decoded1265 : decodeKey 4 [17, 288, 306, 560, 567] = some code1265 := by
  rw [← serial1265]
  exact decodeKey_serial code1265 (by decide) (by decide +kernel)

private def code1266 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 1, 6].get⟩

private def adj1266 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [6, 7, 13], [2, 6], [4, 5], [3, 4], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1266 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1266 : Vector Nat 14 := #v[0, 24, 56, 62, 44, 18, 18, 24, 36, 26, 18, 14, 18, 28]

private theorem bfs1266 : bfsCheck 14 (adjData adj1266) (witnessData witness1266) = true := Eq.refl true

private theorem scores1266 : scoresCheck 14 2 (witnessData witness1266) scaled1266.toList = true := Eq.refl true

private theorem margin1266 : marginCheck 14 (adjData adj1266) scaled1266.toList = true := Eq.refl true

private def vertices1266 : Vector code1266.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1266.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1266.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1266.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1266.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1266.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1266.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1266.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1266.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1266.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1266.extra 4))⟩]

private def edges1266 : List (code1266.Vertex × code1266.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1266.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1266.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1266.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1266.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1266.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1266.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1266.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1266.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1266.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1266.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1266.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1266.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1266.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1266.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1266.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1266.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1266.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1266.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1266.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1266.extra 4))⟩, Sum.inl 3)]

private theorem increasing1266 : MostafaCompact.increasing (vertices1266.toList.map (vertexKey code1266)) = true := Eq.refl true

private theorem verticesChecked1266 : (letI := codeOrder code1266; vertexVector code1266.Vertex) = vertices1266 :=
  vertexVector_of_increasing code1266 vertices1266 increasing1266

private theorem edgesChecked1266 : ((orderedEdges code1266) == edges1266) = true := Eq.refl true

private theorem adjRaw1266 : ((predecessorsFrom code1266 vertices1266 edges1266).toList == adj1266.toList) = true := Eq.refl true

private theorem adjChecked1266 : (letI := codeOrder code1266; indexedPredecessors code1266.graph) = adj1266 := by
  rw [← predecessorsFrom_eq, verticesChecked1266, beq_iff_eq.mp edgesChecked1266]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1266)

private theorem serial1266 : serialCode code1266 = [17, 288, 306, 561, 566] := Eq.refl [17, 288, 306, 561, 566]

private theorem decoded1266 : decodeKey 4 [17, 288, 306, 561, 566] = some code1266 := by
  rw [← serial1266]
  exact decodeKey_serial code1266 (by decide) (by decide +kernel)

private def code1267 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 2, 5].get⟩

private def adj1267 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 8, 13], [2, 6], [4, 5], [3, 8], [4, 7], [3, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1267 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1267 : Vector Nat 14 := #v[0, 24, 58, 55, 39, 26, 24, 18, 14, 31, 22, 16, 16, 23]

private theorem bfs1267 : bfsCheck 14 (adjData adj1267) (witnessData witness1267) = true := Eq.refl true

private theorem scores1267 : scoresCheck 14 2 (witnessData witness1267) scaled1267.toList = true := Eq.refl true

private theorem margin1267 : marginCheck 14 (adjData adj1267) scaled1267.toList = true := Eq.refl true

private def vertices1267 : Vector code1267.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1267.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1267.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1267.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1267.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1267.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1267.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1267.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1267.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1267.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1267.extra 4))⟩]

private def edges1267 : List (code1267.Vertex × code1267.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1267.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1267.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1267.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1267.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1267.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1267.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1267.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1267.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1267.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1267.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1267.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1267.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1267.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1267.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1267.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1267.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1267.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1267.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1267.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1267.extra 4))⟩, Sum.inl 3)]

private theorem increasing1267 : MostafaCompact.increasing (vertices1267.toList.map (vertexKey code1267)) = true := Eq.refl true

private theorem verticesChecked1267 : (letI := codeOrder code1267; vertexVector code1267.Vertex) = vertices1267 :=
  vertexVector_of_increasing code1267 vertices1267 increasing1267

private theorem edgesChecked1267 : ((orderedEdges code1267) == edges1267) = true := Eq.refl true

private theorem adjRaw1267 : ((predecessorsFrom code1267 vertices1267 edges1267).toList == adj1267.toList) = true := Eq.refl true

private theorem adjChecked1267 : (letI := codeOrder code1267; indexedPredecessors code1267.graph) = adj1267 := by
  rw [← predecessorsFrom_eq, verticesChecked1267, beq_iff_eq.mp edgesChecked1267]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1267)

private theorem serial1267 : serialCode code1267 = [17, 288, 306, 562, 565] := Eq.refl [17, 288, 306, 562, 565]

private theorem decoded1267 : decodeKey 4 [17, 288, 306, 562, 565] = some code1267 := by
  rw [← serial1267]
  exact decodeKey_serial code1267 (by decide) (by decide +kernel)

private def code1268 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 3, 4].get⟩

private def adj1268 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 10], [6, 9, 13], [2, 6], [4, 5], [3, 8], [7, 9], [4, 8], [3, 11], [10, 12], [11, 13], [4, 12]]

private def witness1268 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1268 : Vector Nat 14 := #v[0, 24, 59, 55, 39, 27, 25, 21, 15, 15, 26, 18, 14, 18]

private theorem bfs1268 : bfsCheck 14 (adjData adj1268) (witnessData witness1268) = true := Eq.refl true

private theorem scores1268 : scoresCheck 14 2 (witnessData witness1268) scaled1268.toList = true := Eq.refl true

private theorem margin1268 : marginCheck 14 (adjData adj1268) scaled1268.toList = true := Eq.refl true

private def vertices1268 : Vector code1268.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1268.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1268.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1268.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1268.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1268.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1268.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1268.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1268.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1268.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1268.extra 4))⟩]

private def edges1268 : List (code1268.Vertex × code1268.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1268.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1268.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1268.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1268.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1268.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1268.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1268.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1268.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1268.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1268.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1268.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1268.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1268.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1268.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1268.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1268.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1268.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1268.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1268.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1268.extra 4))⟩, Sum.inl 3)]

private theorem increasing1268 : MostafaCompact.increasing (vertices1268.toList.map (vertexKey code1268)) = true := Eq.refl true

private theorem verticesChecked1268 : (letI := codeOrder code1268; vertexVector code1268.Vertex) = vertices1268 :=
  vertexVector_of_increasing code1268 vertices1268 increasing1268

private theorem edgesChecked1268 : ((orderedEdges code1268) == edges1268) = true := Eq.refl true

private theorem adjRaw1268 : ((predecessorsFrom code1268 vertices1268 edges1268).toList == adj1268.toList) = true := Eq.refl true

private theorem adjChecked1268 : (letI := codeOrder code1268; indexedPredecessors code1268.graph) = adj1268 := by
  rw [← predecessorsFrom_eq, verticesChecked1268, beq_iff_eq.mp edgesChecked1268]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1268)

private theorem serial1268 : serialCode code1268 = [17, 288, 306, 563, 564] := Eq.refl [17, 288, 306, 563, 564]

private theorem decoded1268 : decodeKey 4 [17, 288, 306, 563, 564] = some code1268 := by
  rw [← serial1268]
  exact decodeKey_serial code1268 (by decide) (by decide +kernel)

private def code1269 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 0, 6].get⟩

private def adj1269 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 7, 13], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1269 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 3), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1269 : Vector Nat 14 := #v[0, 72, 180, 224, 170, 38, 26, 48, 105, 69, 38, 32, 57, 93]

private theorem bfs1269 : bfsCheck 14 (adjData adj1269) (witnessData witness1269) = true := Eq.refl true

private theorem scores1269 : scoresCheck 14 6 (witnessData witness1269) scaled1269.toList = true := Eq.refl true

private theorem margin1269 : marginCheck 14 (adjData adj1269) scaled1269.toList = true := Eq.refl true

private def vertices1269 : Vector code1269.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1269.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1269.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1269.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1269.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1269.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1269.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1269.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1269.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1269.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1269.extra 4))⟩]

private def edges1269 : List (code1269.Vertex × code1269.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1269.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1269.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1269.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1269.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1269.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1269.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1269.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1269.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1269.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1269.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1269.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1269.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1269.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1269.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1269.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1269.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1269.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1269.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1269.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1269.extra 4))⟩, Sum.inl 3)]

private theorem increasing1269 : MostafaCompact.increasing (vertices1269.toList.map (vertexKey code1269)) = true := Eq.refl true

private theorem verticesChecked1269 : (letI := codeOrder code1269; vertexVector code1269.Vertex) = vertices1269 :=
  vertexVector_of_increasing code1269 vertices1269 increasing1269

private theorem edgesChecked1269 : ((orderedEdges code1269) == edges1269) = true := Eq.refl true

private theorem adjRaw1269 : ((predecessorsFrom code1269 vertices1269 edges1269).toList == adj1269.toList) = true := Eq.refl true

private theorem adjChecked1269 : (letI := codeOrder code1269; indexedPredecessors code1269.graph) = adj1269 := by
  rw [← predecessorsFrom_eq, verticesChecked1269, beq_iff_eq.mp edgesChecked1269]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1269)

private theorem serial1269 : serialCode code1269 = [17, 288, 307, 560, 566] := Eq.refl [17, 288, 307, 560, 566]

private theorem decoded1269 : decodeKey 4 [17, 288, 307, 560, 566] = some code1269 := by
  rw [← serial1269]
  exact decodeKey_serial code1269 (by decide) (by decide +kernel)

private def code1270 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 1, 5].get⟩

private def adj1270 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [7, 8, 13], [2, 6], [5, 7], [4, 6], [3, 4], [3, 10], [9, 11], [10, 12], [11, 13], [4, 12]]

private def witness1270 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1270 : Vector Nat 14 := #v[0, 24, 60, 66, 44, 18, 14, 16, 29, 31, 20, 13, 14, 23]

private theorem bfs1270 : bfsCheck 14 (adjData adj1270) (witnessData witness1270) = true := Eq.refl true

private theorem scores1270 : scoresCheck 14 2 (witnessData witness1270) scaled1270.toList = true := Eq.refl true

private theorem margin1270 : marginCheck 14 (adjData adj1270) scaled1270.toList = true := Eq.refl true

private def vertices1270 : Vector code1270.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1270.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1270.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1270.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1270.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1270.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1270.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1270.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1270.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1270.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1270.extra 4))⟩]

private def edges1270 : List (code1270.Vertex × code1270.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1270.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1270.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1270.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1270.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1270.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1270.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1270.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1270.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1270.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1270.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1270.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1270.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1270.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1270.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1270.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1270.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1270.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1270.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1270.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1270.extra 4))⟩, Sum.inl 3)]

private theorem increasing1270 : MostafaCompact.increasing (vertices1270.toList.map (vertexKey code1270)) = true := Eq.refl true

private theorem verticesChecked1270 : (letI := codeOrder code1270; vertexVector code1270.Vertex) = vertices1270 :=
  vertexVector_of_increasing code1270 vertices1270 increasing1270

private theorem edgesChecked1270 : ((orderedEdges code1270) == edges1270) = true := Eq.refl true

private theorem adjRaw1270 : ((predecessorsFrom code1270 vertices1270 edges1270).toList == adj1270.toList) = true := Eq.refl true

private theorem adjChecked1270 : (letI := codeOrder code1270; indexedPredecessors code1270.graph) = adj1270 := by
  rw [← predecessorsFrom_eq, verticesChecked1270, beq_iff_eq.mp edgesChecked1270]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1270)

private theorem serial1270 : serialCode code1270 = [17, 288, 307, 561, 565] := Eq.refl [17, 288, 307, 561, 565]

private theorem decoded1270 : decodeKey 4 [17, 288, 307, 561, 565] = some code1270 := by
  rw [← serial1270]
  exact decodeKey_serial code1270 (by decide) (by decide +kernel)

private def code1271 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 3, 2, 4].get⟩

private def adj1271 : Vector (List (Fin 14)) 14 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 10], [7, 9, 13], [2, 6], [5, 7], [4, 6], [3, 9], [4, 8], [3, 11], [10, 12], [11, 13], [4, 12]]

private def witness1271 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 3), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (5, 3), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1271 : Vector Nat 14 := #v[0, 72, 185, 178, 112, 74, 62, 63, 68, 56, 81, 56, 44, 53]

private theorem bfs1271 : bfsCheck 14 (adjData adj1271) (witnessData witness1271) = true := Eq.refl true

private theorem scores1271 : scoresCheck 14 6 (witnessData witness1271) scaled1271.toList = true := Eq.refl true

private theorem margin1271 : marginCheck 14 (adjData adj1271) scaled1271.toList = true := Eq.refl true

private def vertices1271 : Vector code1271.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1271.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1271.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1271.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1271.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1271.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1271.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1271.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1271.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1271.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1271.extra 4))⟩]

private def edges1271 : List (code1271.Vertex × code1271.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1271.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1271.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1271.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1271.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1271.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1271.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1271.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1271.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1271.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1271.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1271.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1271.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1271.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1271.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1271.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1271.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1271.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1271.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1271.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1271.extra 4))⟩, Sum.inl 3)]

private theorem increasing1271 : MostafaCompact.increasing (vertices1271.toList.map (vertexKey code1271)) = true := Eq.refl true

private theorem verticesChecked1271 : (letI := codeOrder code1271; vertexVector code1271.Vertex) = vertices1271 :=
  vertexVector_of_increasing code1271 vertices1271 increasing1271

private theorem edgesChecked1271 : ((orderedEdges code1271) == edges1271) = true := Eq.refl true

private theorem adjRaw1271 : ((predecessorsFrom code1271 vertices1271 edges1271).toList == adj1271.toList) = true := Eq.refl true

private theorem adjChecked1271 : (letI := codeOrder code1271; indexedPredecessors code1271.graph) = adj1271 := by
  rw [← predecessorsFrom_eq, verticesChecked1271, beq_iff_eq.mp edgesChecked1271]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1271)

private theorem serial1271 : serialCode code1271 = [17, 288, 307, 562, 564] := Eq.refl [17, 288, 307, 562, 564]

private theorem decoded1271 : decodeKey 4 [17, 288, 307, 562, 564] = some code1271 := by
  rw [← serial1271]
  exact decodeKey_serial code1271 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1260).take 12 = [[17, 288, 305, 560, 568], [17, 288, 305, 561, 567], [17, 288, 305, 562, 566], [17, 288, 305, 563, 565], [17, 288, 305, 564, 564], [17, 288, 306, 560, 567], [17, 288, 306, 561, 566], [17, 288, 306, 562, 565], [17, 288, 306, 563, 564], [17, 288, 307, 560, 566], [17, 288, 307, 561, 565], [17, 288, 307, 562, 564]] :=
  Eq.refl [[17, 288, 305, 560, 568], [17, 288, 305, 561, 567], [17, 288, 305, 562, 566], [17, 288, 305, 563, 565], [17, 288, 305, 564, 564], [17, 288, 306, 560, 567], [17, 288, 306, 561, 566], [17, 288, 306, 562, 565], [17, 288, 306, 563, 564], [17, 288, 307, 560, 566], [17, 288, 307, 561, 565], [17, 288, 307, 562, 564]]

theorem slice1260 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1260 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1260 (MostafaFinal.strict_of_compact code1260 adj1260 witness1260
    scaled1260 6 adjChecked1260.symm bfs1260 scores1260 margin1260)
  (scoresOn_cons decoded1261 (MostafaFinal.strict_of_compact code1261 adj1261 witness1261
    scaled1261 2 adjChecked1261.symm bfs1261 scores1261 margin1261)
  (scoresOn_cons decoded1262 (MostafaFinal.strict_of_compact code1262 adj1262 witness1262
    scaled1262 6 adjChecked1262.symm bfs1262 scores1262 margin1262)
  (scoresOn_cons decoded1263 (MostafaFinal.strict_of_compact code1263 adj1263 witness1263
    scaled1263 2 adjChecked1263.symm bfs1263 scores1263 margin1263)
  (scoresOn_cons decoded1264 (MostafaFinal.strict_of_compact code1264 adj1264 witness1264
    scaled1264 6 adjChecked1264.symm bfs1264 scores1264 margin1264)
  (scoresOn_cons decoded1265 (MostafaFinal.strict_of_compact code1265 adj1265 witness1265
    scaled1265 2 adjChecked1265.symm bfs1265 scores1265 margin1265)
  (scoresOn_cons decoded1266 (MostafaFinal.strict_of_compact code1266 adj1266 witness1266
    scaled1266 2 adjChecked1266.symm bfs1266 scores1266 margin1266)
  (scoresOn_cons decoded1267 (MostafaFinal.strict_of_compact code1267 adj1267 witness1267
    scaled1267 2 adjChecked1267.symm bfs1267 scores1267 margin1267)
  (scoresOn_cons decoded1268 (MostafaFinal.strict_of_compact code1268 adj1268 witness1268
    scaled1268 2 adjChecked1268.symm bfs1268 scores1268 margin1268)
  (scoresOn_cons decoded1269 (MostafaFinal.strict_of_compact code1269 adj1269 witness1269
    scaled1269 6 adjChecked1269.symm bfs1269 scores1269 margin1269)
  (scoresOn_cons decoded1270 (MostafaFinal.strict_of_compact code1270 adj1270 witness1270
    scaled1270 2 adjChecked1270.symm bfs1270 scores1270 margin1270)
  (scoresOn_cons decoded1271 (MostafaFinal.strict_of_compact code1271 adj1271 witness1271
    scaled1271 6 adjChecked1271.symm bfs1271 scores1271 margin1271)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1260N12
