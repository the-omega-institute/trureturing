/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1116N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1116 through 1127. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1116N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1116 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 1, 2].get⟩

private def adj1116 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 10, 11], [2, 4], [9, 10, 12], [2, 8], [7, 9], [6, 8], [4, 6], [4, 12], [6, 11]]

private def witness1116 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1116 : Vector Nat 13 := #v[0, 22, 65, 40, 42, 42, 21, 24, 20, 18, 12, 12, 6]

private theorem bfs1116 : bfsCheck 13 (adjData adj1116) (witnessData witness1116) = true := Eq.refl true

private theorem scores1116 : scoresCheck 13 2 (witnessData witness1116) scaled1116.toList = true := Eq.refl true

private theorem margin1116 : marginCheck 13 (adjData adj1116) scaled1116.toList = true := Eq.refl true

private def vertices1116 : Vector code1116.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1116.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1116.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1116.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1116.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1116.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1116.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1116.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1116.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1116.extra 4))⟩]

private def edges1116 : List (code1116.Vertex × code1116.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1116.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1116.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1116.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1116.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1116.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1116.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1116.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1116.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1116.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1116.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1116.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1116.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1116.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1116.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1116.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1116.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1116.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1116.extra 4))⟩, Sum.inl 3)]

private theorem increasing1116 : MostafaCompact.increasing (vertices1116.toList.map (vertexKey code1116)) = true := Eq.refl true

private theorem verticesChecked1116 : (letI := codeOrder code1116; vertexVector code1116.Vertex) = vertices1116 :=
  vertexVector_of_increasing code1116 vertices1116 increasing1116

private theorem edgesChecked1116 : ((orderedEdges code1116) == edges1116) = true := Eq.refl true

private theorem adjRaw1116 : ((predecessorsFrom code1116 vertices1116 edges1116).toList == adj1116.toList) = true := Eq.refl true

private theorem adjChecked1116 : (letI := codeOrder code1116; indexedPredecessors code1116.graph) = adj1116 := by
  rw [← predecessorsFrom_eq, verticesChecked1116, beq_iff_eq.mp edgesChecked1116]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1116)

private theorem serial1116 : serialCode code1116 = [18, 289, 307, 561, 562] := Eq.refl [18, 289, 307, 561, 562]

private theorem decoded1116 : decodeKey 4 [18, 289, 307, 561, 562] = some code1116 := by
  rw [← serial1116]
  exact decodeKey_serial code1116 (by decide) (by decide +kernel)

private def code1117 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 4, 0, 2].get⟩

private def adj1117 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 11], [2, 4], [4, 10, 12], [2, 8], [7, 9], [8, 10], [6, 9], [4, 12], [6, 11]]

private def witness1117 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1117 : Vector Nat 13 := #v[0, 66, 201, 120, 137, 132, 92, 74, 56, 48, 51, 20, 11]

private theorem bfs1117 : bfsCheck 13 (adjData adj1117) (witnessData witness1117) = true := Eq.refl true

private theorem scores1117 : scoresCheck 13 6 (witnessData witness1117) scaled1117.toList = true := Eq.refl true

private theorem margin1117 : marginCheck 13 (adjData adj1117) scaled1117.toList = true := Eq.refl true

private def vertices1117 : Vector code1117.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1117.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1117.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1117.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1117.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1117.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1117.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1117.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1117.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1117.extra 4))⟩]

private def edges1117 : List (code1117.Vertex × code1117.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1117.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1117.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1117.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1117.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1117.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1117.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1117.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1117.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1117.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1117.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1117.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1117.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1117.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1117.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1117.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1117.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1117.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1117.extra 4))⟩, Sum.inl 3)]

private theorem increasing1117 : MostafaCompact.increasing (vertices1117.toList.map (vertexKey code1117)) = true := Eq.refl true

private theorem verticesChecked1117 : (letI := codeOrder code1117; vertexVector code1117.Vertex) = vertices1117 :=
  vertexVector_of_increasing code1117 vertices1117 increasing1117

private theorem edgesChecked1117 : ((orderedEdges code1117) == edges1117) = true := Eq.refl true

private theorem adjRaw1117 : ((predecessorsFrom code1117 vertices1117 edges1117).toList == adj1117.toList) = true := Eq.refl true

private theorem adjChecked1117 : (letI := codeOrder code1117; indexedPredecessors code1117.graph) = adj1117 := by
  rw [← predecessorsFrom_eq, verticesChecked1117, beq_iff_eq.mp edgesChecked1117]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1117)

private theorem serial1117 : serialCode code1117 = [18, 289, 308, 560, 562] := Eq.refl [18, 289, 308, 560, 562]

private theorem decoded1117 : decodeKey 4 [18, 289, 308, 560, 562] = some code1117 := by
  rw [← serial1117]
  exact decodeKey_serial code1117 (by decide) (by decide +kernel)

private def code1118 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 4, 1, 1].get⟩

private def adj1118 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 11, 12], [2, 4], [10, 11, 12], [2, 8], [7, 9], [8, 10], [6, 9], [4, 6], [4, 6]]

private def witness1118 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 1), (7, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 2), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1118 : Vector Nat 13 := #v[0, 22, 68, 40, 37, 40, 19, 30, 24, 20, 16, 9, 9]

private theorem bfs1118 : bfsCheck 13 (adjData adj1118) (witnessData witness1118) = true := Eq.refl true

private theorem scores1118 : scoresCheck 13 2 (witnessData witness1118) scaled1118.toList = true := Eq.refl true

private theorem margin1118 : marginCheck 13 (adjData adj1118) scaled1118.toList = true := Eq.refl true

private def vertices1118 : Vector code1118.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1118.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1118.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1118.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1118.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1118.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1118.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1118.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1118.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1118.extra 4))⟩]

private def edges1118 : List (code1118.Vertex × code1118.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1118.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1118.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1118.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1118.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1118.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1118.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1118.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1118.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1118.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1118.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1118.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1118.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1118.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1118.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1118.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1118.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1118.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1118.extra 4))⟩, Sum.inl 3)]

private theorem increasing1118 : MostafaCompact.increasing (vertices1118.toList.map (vertexKey code1118)) = true := Eq.refl true

private theorem verticesChecked1118 : (letI := codeOrder code1118; vertexVector code1118.Vertex) = vertices1118 :=
  vertexVector_of_increasing code1118 vertices1118 increasing1118

private theorem edgesChecked1118 : ((orderedEdges code1118) == edges1118) = true := Eq.refl true

private theorem adjRaw1118 : ((predecessorsFrom code1118 vertices1118 edges1118).toList == adj1118.toList) = true := Eq.refl true

private theorem adjChecked1118 : (letI := codeOrder code1118; indexedPredecessors code1118.graph) = adj1118 := by
  rw [← predecessorsFrom_eq, verticesChecked1118, beq_iff_eq.mp edgesChecked1118]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1118)

private theorem serial1118 : serialCode code1118 = [18, 289, 308, 561, 561] := Eq.refl [18, 289, 308, 561, 561]

private theorem decoded1118 : decodeKey 4 [18, 289, 308, 561, 561] = some code1118 := by
  rw [← serial1118]
  exact decodeKey_serial code1118 (by decide) (by decide +kernel)

private def code1119 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 0, 3].get⟩

private def adj1119 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 10], [2, 7], [4, 9, 12], [4, 5], [2, 9], [6, 8], [4, 11], [10, 12], [6, 11]]

private def witness1119 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1119 : Vector Nat 13 := #v[0, 22, 60, 40, 36, 30, 36, 30, 30, 30, 10, 2, 10]

private theorem bfs1119 : bfsCheck 13 (adjData adj1119) (witnessData witness1119) = true := Eq.refl true

private theorem scores1119 : scoresCheck 13 2 (witnessData witness1119) scaled1119.toList = true := Eq.refl true

private theorem margin1119 : marginCheck 13 (adjData adj1119) scaled1119.toList = true := Eq.refl true

private def vertices1119 : Vector code1119.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1119.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1119.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1119.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1119.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1119.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1119.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1119.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1119.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1119.extra 4))⟩]

private def edges1119 : List (code1119.Vertex × code1119.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1119.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1119.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1119.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1119.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1119.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1119.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1119.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1119.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1119.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1119.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1119.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1119.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1119.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1119.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1119.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1119.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1119.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1119.extra 4))⟩, Sum.inl 3)]

private theorem increasing1119 : MostafaCompact.increasing (vertices1119.toList.map (vertexKey code1119)) = true := Eq.refl true

private theorem verticesChecked1119 : (letI := codeOrder code1119; vertexVector code1119.Vertex) = vertices1119 :=
  vertexVector_of_increasing code1119 vertices1119 increasing1119

private theorem edgesChecked1119 : ((orderedEdges code1119) == edges1119) = true := Eq.refl true

private theorem adjRaw1119 : ((predecessorsFrom code1119 vertices1119 edges1119).toList == adj1119.toList) = true := Eq.refl true

private theorem adjChecked1119 : (letI := codeOrder code1119; indexedPredecessors code1119.graph) = adj1119 := by
  rw [← predecessorsFrom_eq, verticesChecked1119, beq_iff_eq.mp edgesChecked1119]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1119)

private theorem serial1119 : serialCode code1119 = [18, 290, 306, 560, 563] := Eq.refl [18, 290, 306, 560, 563]

private theorem decoded1119 : decodeKey 4 [18, 290, 306, 560, 563] = some code1119 := by
  rw [← serial1119]
  exact decodeKey_serial code1119 (by decide) (by decide +kernel)

private def code1120 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 1, 2].get⟩

private def adj1120 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 10, 11], [2, 7], [9, 10, 12], [4, 5], [2, 9], [6, 8], [4, 6], [4, 12], [6, 11]]

private def witness1120 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 2), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1120 : Vector Nat 13 := #v[0, 22, 63, 40, 30, 32, 30, 30, 32, 30, 9, 6, 6]

private theorem bfs1120 : bfsCheck 13 (adjData adj1120) (witnessData witness1120) = true := Eq.refl true

private theorem scores1120 : scoresCheck 13 2 (witnessData witness1120) scaled1120.toList = true := Eq.refl true

private theorem margin1120 : marginCheck 13 (adjData adj1120) scaled1120.toList = true := Eq.refl true

private def vertices1120 : Vector code1120.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1120.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1120.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1120.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1120.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1120.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1120.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1120.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1120.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1120.extra 4))⟩]

private def edges1120 : List (code1120.Vertex × code1120.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1120.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1120.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1120.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1120.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1120.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1120.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1120.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1120.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1120.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1120.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1120.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1120.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1120.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1120.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1120.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1120.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1120.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1120.extra 4))⟩, Sum.inl 3)]

private theorem increasing1120 : MostafaCompact.increasing (vertices1120.toList.map (vertexKey code1120)) = true := Eq.refl true

private theorem verticesChecked1120 : (letI := codeOrder code1120; vertexVector code1120.Vertex) = vertices1120 :=
  vertexVector_of_increasing code1120 vertices1120 increasing1120

private theorem edgesChecked1120 : ((orderedEdges code1120) == edges1120) = true := Eq.refl true

private theorem adjRaw1120 : ((predecessorsFrom code1120 vertices1120 edges1120).toList == adj1120.toList) = true := Eq.refl true

private theorem adjChecked1120 : (letI := codeOrder code1120; indexedPredecessors code1120.graph) = adj1120 := by
  rw [← predecessorsFrom_eq, verticesChecked1120, beq_iff_eq.mp edgesChecked1120]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1120)

private theorem serial1120 : serialCode code1120 = [18, 290, 306, 561, 562] := Eq.refl [18, 290, 306, 561, 562]

private theorem decoded1120 : decodeKey 4 [18, 290, 306, 561, 562] = some code1120 := by
  rw [← serial1120]
  exact decodeKey_serial code1120 (by decide) (by decide +kernel)

private def code1121 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 3, 0, 2].get⟩

private def adj1121 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 11], [2, 7], [4, 10, 12], [4, 5], [2, 9], [8, 10], [6, 9], [4, 12], [6, 11]]

private def witness1121 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 2), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(8, 3), (7, 3), (5, 3), (6, 3), (2, 2), (4, 2), (1, 1), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1121 : Vector Nat 13 := #v[0, 66, 191, 120, 113, 114, 86, 108, 80, 72, 66, 17, 11]

private theorem bfs1121 : bfsCheck 13 (adjData adj1121) (witnessData witness1121) = true := Eq.refl true

private theorem scores1121 : scoresCheck 13 6 (witnessData witness1121) scaled1121.toList = true := Eq.refl true

private theorem margin1121 : marginCheck 13 (adjData adj1121) scaled1121.toList = true := Eq.refl true

private def vertices1121 : Vector code1121.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1121.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1121.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1121.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1121.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1121.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1121.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1121.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1121.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1121.extra 4))⟩]

private def edges1121 : List (code1121.Vertex × code1121.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1121.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1121.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1121.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1121.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1121.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1121.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1121.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1121.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1121.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1121.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1121.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1121.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1121.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1121.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1121.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1121.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1121.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1121.extra 4))⟩, Sum.inl 3)]

private theorem increasing1121 : MostafaCompact.increasing (vertices1121.toList.map (vertexKey code1121)) = true := Eq.refl true

private theorem verticesChecked1121 : (letI := codeOrder code1121; vertexVector code1121.Vertex) = vertices1121 :=
  vertexVector_of_increasing code1121 vertices1121 increasing1121

private theorem edgesChecked1121 : ((orderedEdges code1121) == edges1121) = true := Eq.refl true

private theorem adjRaw1121 : ((predecessorsFrom code1121 vertices1121 edges1121).toList == adj1121.toList) = true := Eq.refl true

private theorem adjChecked1121 : (letI := codeOrder code1121; indexedPredecessors code1121.graph) = adj1121 := by
  rw [← predecessorsFrom_eq, verticesChecked1121, beq_iff_eq.mp edgesChecked1121]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1121)

private theorem serial1121 : serialCode code1121 = [18, 290, 307, 560, 562] := Eq.refl [18, 290, 307, 560, 562]

private theorem decoded1121 : decodeKey 4 [18, 290, 307, 560, 562] = some code1121 := by
  rw [← serial1121]
  exact decodeKey_serial code1121 (by decide) (by decide +kernel)

private def code1122 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 3, 1, 1].get⟩

private def adj1122 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 11, 12], [2, 7], [10, 11, 12], [4, 5], [2, 9], [8, 10], [6, 9], [4, 6], [4, 6]]

private def witness1122 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 2), (4, 2), (0, 1), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (4, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1122 : Vector Nat 13 := #v[0, 22, 66, 40, 31, 38, 19, 34, 30, 26, 22, 6, 6]

private theorem bfs1122 : bfsCheck 13 (adjData adj1122) (witnessData witness1122) = true := Eq.refl true

private theorem scores1122 : scoresCheck 13 2 (witnessData witness1122) scaled1122.toList = true := Eq.refl true

private theorem margin1122 : marginCheck 13 (adjData adj1122) scaled1122.toList = true := Eq.refl true

private def vertices1122 : Vector code1122.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1122.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1122.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1122.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1122.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1122.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1122.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1122.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1122.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1122.extra 4))⟩]

private def edges1122 : List (code1122.Vertex × code1122.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1122.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1122.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1122.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1122.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1122.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1122.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1122.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1122.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1122.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1122.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1122.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1122.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1122.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1122.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1122.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1122.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1122.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1122.extra 4))⟩, Sum.inl 3)]

private theorem increasing1122 : MostafaCompact.increasing (vertices1122.toList.map (vertexKey code1122)) = true := Eq.refl true

private theorem verticesChecked1122 : (letI := codeOrder code1122; vertexVector code1122.Vertex) = vertices1122 :=
  vertexVector_of_increasing code1122 vertices1122 increasing1122

private theorem edgesChecked1122 : ((orderedEdges code1122) == edges1122) = true := Eq.refl true

private theorem adjRaw1122 : ((predecessorsFrom code1122 vertices1122 edges1122).toList == adj1122.toList) = true := Eq.refl true

private theorem adjChecked1122 : (letI := codeOrder code1122; indexedPredecessors code1122.graph) = adj1122 := by
  rw [← predecessorsFrom_eq, verticesChecked1122, beq_iff_eq.mp edgesChecked1122]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1122)

private theorem serial1122 : serialCode code1122 = [18, 290, 307, 561, 561] := Eq.refl [18, 290, 307, 561, 561]

private theorem decoded1122 : decodeKey 4 [18, 290, 307, 561, 561] = some code1122 := by
  rw [← serial1122]
  exact decodeKey_serial code1122 (by decide) (by decide +kernel)

private def code1123 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 0, 6].get⟩

private def adj1123 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 5, 7], [2, 4, 12], [2, 3], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1123 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 2), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1123 : Vector Nat 13 := #v[0, 22, 64, 40, 39, 39, 54, 29, 19, 9, 9, 19, 29]

private theorem bfs1123 : bfsCheck 13 (adjData adj1123) (witnessData witness1123) = true := Eq.refl true

private theorem scores1123 : scoresCheck 13 2 (witnessData witness1123) scaled1123.toList = true := Eq.refl true

private theorem margin1123 : marginCheck 13 (adjData adj1123) scaled1123.toList = true := Eq.refl true

private def vertices1123 : Vector code1123.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1123.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1123.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1123.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1123.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1123.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1123.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1123.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1123.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1123.extra 4))⟩]

private def edges1123 : List (code1123.Vertex × code1123.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1123.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1123.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1123.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1123.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1123.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1123.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1123.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1123.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1123.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1123.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1123.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1123.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1123.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1123.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1123.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1123.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1123.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1123.extra 4))⟩, Sum.inl 3)]

private theorem increasing1123 : MostafaCompact.increasing (vertices1123.toList.map (vertexKey code1123)) = true := Eq.refl true

private theorem verticesChecked1123 : (letI := codeOrder code1123; vertexVector code1123.Vertex) = vertices1123 :=
  vertexVector_of_increasing code1123 vertices1123 increasing1123

private theorem edgesChecked1123 : ((orderedEdges code1123) == edges1123) = true := Eq.refl true

private theorem adjRaw1123 : ((predecessorsFrom code1123 vertices1123 edges1123).toList == adj1123.toList) = true := Eq.refl true

private theorem adjChecked1123 : (letI := codeOrder code1123; indexedPredecessors code1123.graph) = adj1123 := by
  rw [← predecessorsFrom_eq, verticesChecked1123, beq_iff_eq.mp edgesChecked1123]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1123)

private theorem serial1123 : serialCode code1123 = [19, 288, 304, 560, 566] := Eq.refl [19, 288, 304, 560, 566]

private theorem decoded1123 : decodeKey 4 [19, 288, 304, 560, 566] = some code1123 := by
  rw [← serial1123]
  exact decodeKey_serial code1123 (by decide) (by decide +kernel)

private def code1124 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 1, 5].get⟩

private def adj1124 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 8], [2, 7, 12], [2, 3], [4, 5], [4, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1124 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (2, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 3), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (3, 1), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 3), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1124 : Vector Nat 13 := #v[0, 66, 207, 120, 119, 119, 162, 15, 72, 40, 24, 40, 72]

private theorem bfs1124 : bfsCheck 13 (adjData adj1124) (witnessData witness1124) = true := Eq.refl true

private theorem scores1124 : scoresCheck 13 6 (witnessData witness1124) scaled1124.toList = true := Eq.refl true

private theorem margin1124 : marginCheck 13 (adjData adj1124) scaled1124.toList = true := Eq.refl true

private def vertices1124 : Vector code1124.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1124.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1124.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1124.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1124.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1124.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1124.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1124.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1124.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1124.extra 4))⟩]

private def edges1124 : List (code1124.Vertex × code1124.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1124.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1124.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1124.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1124.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1124.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1124.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1124.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1124.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1124.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1124.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1124.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1124.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1124.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1124.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1124.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1124.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1124.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1124.extra 4))⟩, Sum.inl 3)]

private theorem increasing1124 : MostafaCompact.increasing (vertices1124.toList.map (vertexKey code1124)) = true := Eq.refl true

private theorem verticesChecked1124 : (letI := codeOrder code1124; vertexVector code1124.Vertex) = vertices1124 :=
  vertexVector_of_increasing code1124 vertices1124 increasing1124

private theorem edgesChecked1124 : ((orderedEdges code1124) == edges1124) = true := Eq.refl true

private theorem adjRaw1124 : ((predecessorsFrom code1124 vertices1124 edges1124).toList == adj1124.toList) = true := Eq.refl true

private theorem adjChecked1124 : (letI := codeOrder code1124; indexedPredecessors code1124.graph) = adj1124 := by
  rw [← predecessorsFrom_eq, verticesChecked1124, beq_iff_eq.mp edgesChecked1124]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1124)

private theorem serial1124 : serialCode code1124 = [19, 288, 304, 561, 565] := Eq.refl [19, 288, 304, 561, 565]

private theorem decoded1124 : decodeKey 4 [19, 288, 304, 561, 565] = some code1124 := by
  rw [← serial1124]
  exact decodeKey_serial code1124 (by decide) (by decide +kernel)

private def code1125 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 2, 4].get⟩

private def adj1125 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 9], [2, 8, 12], [2, 3], [4, 8], [5, 7], [4, 10], [9, 11], [10, 12], [5, 11]]

private def witness1125 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1125 : Vector Nat 13 := #v[0, 22, 70, 40, 40, 40, 54, 5, 5, 18, 7, 7, 18]

private theorem bfs1125 : bfsCheck 13 (adjData adj1125) (witnessData witness1125) = true := Eq.refl true

private theorem scores1125 : scoresCheck 13 2 (witnessData witness1125) scaled1125.toList = true := Eq.refl true

private theorem margin1125 : marginCheck 13 (adjData adj1125) scaled1125.toList = true := Eq.refl true

private def vertices1125 : Vector code1125.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1125.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1125.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1125.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1125.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1125.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1125.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1125.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1125.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1125.extra 4))⟩]

private def edges1125 : List (code1125.Vertex × code1125.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1125.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1125.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1125.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1125.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1125.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1125.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1125.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1125.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1125.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1125.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1125.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1125.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1125.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1125.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1125.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1125.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1125.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1125.extra 4))⟩, Sum.inl 3)]

private theorem increasing1125 : MostafaCompact.increasing (vertices1125.toList.map (vertexKey code1125)) = true := Eq.refl true

private theorem verticesChecked1125 : (letI := codeOrder code1125; vertexVector code1125.Vertex) = vertices1125 :=
  vertexVector_of_increasing code1125 vertices1125 increasing1125

private theorem edgesChecked1125 : ((orderedEdges code1125) == edges1125) = true := Eq.refl true

private theorem adjRaw1125 : ((predecessorsFrom code1125 vertices1125 edges1125).toList == adj1125.toList) = true := Eq.refl true

private theorem adjChecked1125 : (letI := codeOrder code1125; indexedPredecessors code1125.graph) = adj1125 := by
  rw [← predecessorsFrom_eq, verticesChecked1125, beq_iff_eq.mp edgesChecked1125]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1125)

private theorem serial1125 : serialCode code1125 = [19, 288, 304, 562, 564] := Eq.refl [19, 288, 304, 562, 564]

private theorem decoded1125 : decodeKey 4 [19, 288, 304, 562, 564] = some code1125 := by
  rw [← serial1125]
  exact decodeKey_serial code1125 (by decide) (by decide +kernel)

private def code1126 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 3, 3].get⟩

private def adj1126 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 10], [2, 9, 12], [2, 3], [4, 8], [7, 9], [5, 8], [4, 11], [10, 12], [5, 11]]

private def witness1126 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1126 : Vector Nat 13 := #v[0, 66, 214, 120, 125, 125, 162, 35, 16, 35, 35, 16, 35]

private theorem bfs1126 : bfsCheck 13 (adjData adj1126) (witnessData witness1126) = true := Eq.refl true

private theorem scores1126 : scoresCheck 13 6 (witnessData witness1126) scaled1126.toList = true := Eq.refl true

private theorem margin1126 : marginCheck 13 (adjData adj1126) scaled1126.toList = true := Eq.refl true

private def vertices1126 : Vector code1126.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1126.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1126.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1126.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1126.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1126.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1126.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1126.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1126.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1126.extra 4))⟩]

private def edges1126 : List (code1126.Vertex × code1126.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1126.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1126.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1126.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1126.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1126.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1126.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1126.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1126.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1126.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1126.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1126.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1126.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1126.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1126.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1126.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1126.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1126.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1126.extra 4))⟩, Sum.inl 3)]

private theorem increasing1126 : MostafaCompact.increasing (vertices1126.toList.map (vertexKey code1126)) = true := Eq.refl true

private theorem verticesChecked1126 : (letI := codeOrder code1126; vertexVector code1126.Vertex) = vertices1126 :=
  vertexVector_of_increasing code1126 vertices1126 increasing1126

private theorem edgesChecked1126 : ((orderedEdges code1126) == edges1126) = true := Eq.refl true

private theorem adjRaw1126 : ((predecessorsFrom code1126 vertices1126 edges1126).toList == adj1126.toList) = true := Eq.refl true

private theorem adjChecked1126 : (letI := codeOrder code1126; indexedPredecessors code1126.graph) = adj1126 := by
  rw [← predecessorsFrom_eq, verticesChecked1126, beq_iff_eq.mp edgesChecked1126]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1126)

private theorem serial1126 : serialCode code1126 = [19, 288, 304, 563, 563] := Eq.refl [19, 288, 304, 563, 563]

private theorem decoded1126 : decodeKey 4 [19, 288, 304, 563, 563] = some code1126 := by
  rw [← serial1126]
  exact decodeKey_serial code1126 (by decide) (by decide +kernel)

private def code1127 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 0, 5].get⟩

private def adj1127 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 7, 12], [2, 3], [2, 5], [4, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1127 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (3, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1127 : Vector Nat 13 := #v[0, 22, 67, 40, 55, 35, 54, 15, 28, 16, 6, 8, 20]

private theorem bfs1127 : bfsCheck 13 (adjData adj1127) (witnessData witness1127) = true := Eq.refl true

private theorem scores1127 : scoresCheck 13 2 (witnessData witness1127) scaled1127.toList = true := Eq.refl true

private theorem margin1127 : marginCheck 13 (adjData adj1127) scaled1127.toList = true := Eq.refl true

private def vertices1127 : Vector code1127.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1127.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1127.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1127.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1127.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1127.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1127.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1127.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1127.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1127.extra 4))⟩]

private def edges1127 : List (code1127.Vertex × code1127.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1127.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1127.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1127.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1127.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1127.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1127.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1127.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1127.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1127.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1127.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1127.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1127.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1127.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1127.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1127.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1127.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1127.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1127.extra 4))⟩, Sum.inl 3)]

private theorem increasing1127 : MostafaCompact.increasing (vertices1127.toList.map (vertexKey code1127)) = true := Eq.refl true

private theorem verticesChecked1127 : (letI := codeOrder code1127; vertexVector code1127.Vertex) = vertices1127 :=
  vertexVector_of_increasing code1127 vertices1127 increasing1127

private theorem edgesChecked1127 : ((orderedEdges code1127) == edges1127) = true := Eq.refl true

private theorem adjRaw1127 : ((predecessorsFrom code1127 vertices1127 edges1127).toList == adj1127.toList) = true := Eq.refl true

private theorem adjChecked1127 : (letI := codeOrder code1127; indexedPredecessors code1127.graph) = adj1127 := by
  rw [← predecessorsFrom_eq, verticesChecked1127, beq_iff_eq.mp edgesChecked1127]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1127)

private theorem serial1127 : serialCode code1127 = [19, 288, 305, 560, 565] := Eq.refl [19, 288, 305, 560, 565]

private theorem decoded1127 : decodeKey 4 [19, 288, 305, 560, 565] = some code1127 := by
  rw [← serial1127]
  exact decodeKey_serial code1127 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1116).take 12 = [[18, 289, 307, 561, 562], [18, 289, 308, 560, 562], [18, 289, 308, 561, 561], [18, 290, 306, 560, 563], [18, 290, 306, 561, 562], [18, 290, 307, 560, 562], [18, 290, 307, 561, 561], [19, 288, 304, 560, 566], [19, 288, 304, 561, 565], [19, 288, 304, 562, 564], [19, 288, 304, 563, 563], [19, 288, 305, 560, 565]] :=
  Eq.refl [[18, 289, 307, 561, 562], [18, 289, 308, 560, 562], [18, 289, 308, 561, 561], [18, 290, 306, 560, 563], [18, 290, 306, 561, 562], [18, 290, 307, 560, 562], [18, 290, 307, 561, 561], [19, 288, 304, 560, 566], [19, 288, 304, 561, 565], [19, 288, 304, 562, 564], [19, 288, 304, 563, 563], [19, 288, 305, 560, 565]]

theorem slice1116 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1116 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1116 (MostafaFinal.strict_of_compact code1116 adj1116 witness1116
    scaled1116 2 adjChecked1116.symm bfs1116 scores1116 margin1116)
  (scoresOn_cons decoded1117 (MostafaFinal.strict_of_compact code1117 adj1117 witness1117
    scaled1117 6 adjChecked1117.symm bfs1117 scores1117 margin1117)
  (scoresOn_cons decoded1118 (MostafaFinal.strict_of_compact code1118 adj1118 witness1118
    scaled1118 2 adjChecked1118.symm bfs1118 scores1118 margin1118)
  (scoresOn_cons decoded1119 (MostafaFinal.strict_of_compact code1119 adj1119 witness1119
    scaled1119 2 adjChecked1119.symm bfs1119 scores1119 margin1119)
  (scoresOn_cons decoded1120 (MostafaFinal.strict_of_compact code1120 adj1120 witness1120
    scaled1120 2 adjChecked1120.symm bfs1120 scores1120 margin1120)
  (scoresOn_cons decoded1121 (MostafaFinal.strict_of_compact code1121 adj1121 witness1121
    scaled1121 6 adjChecked1121.symm bfs1121 scores1121 margin1121)
  (scoresOn_cons decoded1122 (MostafaFinal.strict_of_compact code1122 adj1122 witness1122
    scaled1122 2 adjChecked1122.symm bfs1122 scores1122 margin1122)
  (scoresOn_cons decoded1123 (MostafaFinal.strict_of_compact code1123 adj1123 witness1123
    scaled1123 2 adjChecked1123.symm bfs1123 scores1123 margin1123)
  (scoresOn_cons decoded1124 (MostafaFinal.strict_of_compact code1124 adj1124 witness1124
    scaled1124 6 adjChecked1124.symm bfs1124 scores1124 margin1124)
  (scoresOn_cons decoded1125 (MostafaFinal.strict_of_compact code1125 adj1125 witness1125
    scaled1125 2 adjChecked1125.symm bfs1125 scores1125 margin1125)
  (scoresOn_cons decoded1126 (MostafaFinal.strict_of_compact code1126 adj1126 witness1126
    scaled1126 6 adjChecked1126.symm bfs1126 scores1126 margin1126)
  (scoresOn_cons decoded1127 (MostafaFinal.strict_of_compact code1127 adj1127 witness1127
    scaled1127 2 adjChecked1127.symm bfs1127 scores1127 margin1127)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1116N12Extra
