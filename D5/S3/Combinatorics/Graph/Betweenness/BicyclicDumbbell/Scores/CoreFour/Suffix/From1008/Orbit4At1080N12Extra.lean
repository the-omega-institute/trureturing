/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1080N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1080 through 1091. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1080N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1080 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 5, 0, 2].get⟩

private def adj1080 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 11], [2, 3], [3, 10, 12], [2, 7], [6, 8], [7, 9], [8, 10], [5, 9], [3, 12], [5, 11]]

private def witness1080 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1080 : Vector Nat 13 := #v[0, 22, 58, 46, 42, 36, 26, 20, 18, 18, 22, 6, 4]

private theorem bfs1080 : bfsCheck 13 (adjData adj1080) (witnessData witness1080) = true := Eq.refl true

private theorem scores1080 : scoresCheck 13 2 (witnessData witness1080) scaled1080.toList = true := Eq.refl true

private theorem margin1080 : marginCheck 13 (adjData adj1080) scaled1080.toList = true := Eq.refl true

private def vertices1080 : Vector code1080.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1080.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1080.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1080.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1080.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1080.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1080.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1080.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1080.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1080.extra 4))⟩]

private def edges1080 : List (code1080.Vertex × code1080.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1080.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1080.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1080.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1080.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1080.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1080.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1080.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1080.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1080.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1080.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1080.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1080.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1080.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1080.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1080.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1080.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1080.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1080.extra 4))⟩, Sum.inl 3)]

private theorem increasing1080 : MostafaCompact.increasing (vertices1080.toList.map (vertexKey code1080)) = true := Eq.refl true

private theorem verticesChecked1080 : (letI := codeOrder code1080; vertexVector code1080.Vertex) = vertices1080 :=
  vertexVector_of_increasing code1080 vertices1080 increasing1080

private theorem edgesChecked1080 : ((orderedEdges code1080) == edges1080) = true := Eq.refl true

private theorem adjRaw1080 : ((predecessorsFrom code1080 vertices1080 edges1080).toList == adj1080.toList) = true := Eq.refl true

private theorem adjChecked1080 : (letI := codeOrder code1080; indexedPredecessors code1080.graph) = adj1080 := by
  rw [← predecessorsFrom_eq, verticesChecked1080, beq_iff_eq.mp edgesChecked1080]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1080)

private theorem serial1080 : serialCode code1080 = [17, 289, 309, 560, 562] := Eq.refl [17, 289, 309, 560, 562]

private theorem decoded1080 : decodeKey 4 [17, 289, 309, 560, 562] = some code1080 := by
  rw [← serial1080]
  exact decodeKey_serial code1080 (by decide) (by decide +kernel)

private def code1081 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 5, 1, 1].get⟩

private def adj1081 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 12], [2, 3], [10, 11, 12], [2, 7], [6, 8], [7, 9], [8, 11], [3, 5], [5, 9], [3, 5]]

private def witness1081 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (7, 3), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 3), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 3), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 3), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 3), (2, 1), (4, 2), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (5, 3), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (5, 3), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(7, 3), (6, 3), (5, 3), (3, 2), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled1081 : Vector Nat 13 := #v[0, 66, 176, 119, 120, 83, 88, 72, 64, 60, 36, 64, 36]

private theorem bfs1081 : bfsCheck 13 (adjData adj1081) (witnessData witness1081) = true := Eq.refl true

private theorem scores1081 : scoresCheck 13 6 (witnessData witness1081) scaled1081.toList = true := Eq.refl true

private theorem margin1081 : marginCheck 13 (adjData adj1081) scaled1081.toList = true := Eq.refl true

private def vertices1081 : Vector code1081.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1081.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1081.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1081.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1081.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1081.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1081.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1081.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1081.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1081.extra 4))⟩]

private def edges1081 : List (code1081.Vertex × code1081.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1081.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1081.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1081.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1081.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1081.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1081.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1081.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1081.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1081.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1081.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1081.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1081.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1081.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1081.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1081.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1081.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1081.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1081.extra 4))⟩, Sum.inl 3)]

private theorem increasing1081 : MostafaCompact.increasing (vertices1081.toList.map (vertexKey code1081)) = true := Eq.refl true

private theorem verticesChecked1081 : (letI := codeOrder code1081; vertexVector code1081.Vertex) = vertices1081 :=
  vertexVector_of_increasing code1081 vertices1081 increasing1081

private theorem edgesChecked1081 : ((orderedEdges code1081) == edges1081) = true := Eq.refl true

private theorem adjRaw1081 : ((predecessorsFrom code1081 vertices1081 edges1081).toList == adj1081.toList) = true := Eq.refl true

private theorem adjChecked1081 : (letI := codeOrder code1081; indexedPredecessors code1081.graph) = adj1081 := by
  rw [← predecessorsFrom_eq, verticesChecked1081, beq_iff_eq.mp edgesChecked1081]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1081)

private theorem serial1081 : serialCode code1081 = [17, 289, 309, 561, 561] := Eq.refl [17, 289, 309, 561, 561]

private theorem decoded1081 : decodeKey 4 [17, 289, 309, 561, 561] = some code1081 := by
  rw [← serial1081]
  exact decodeKey_serial code1081 (by decide) (by decide +kernel)

private def code1082 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 0, 4].get⟩

private def adj1082 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 8, 12], [3, 4], [2, 8], [5, 7], [3, 10], [9, 11], [10, 12], [5, 11]]

private def witness1082 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 2), (5, 2), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1082 : Vector Nat 13 := #v[0, 22, 46, 44, 26, 44, 30, 26, 30, 18, 6, 6, 18]

private theorem bfs1082 : bfsCheck 13 (adjData adj1082) (witnessData witness1082) = true := Eq.refl true

private theorem scores1082 : scoresCheck 13 2 (witnessData witness1082) scaled1082.toList = true := Eq.refl true

private theorem margin1082 : marginCheck 13 (adjData adj1082) scaled1082.toList = true := Eq.refl true

private def vertices1082 : Vector code1082.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1082.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1082.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1082.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1082.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1082.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1082.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1082.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1082.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1082.extra 4))⟩]

private def edges1082 : List (code1082.Vertex × code1082.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1082.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1082.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1082.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1082.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1082.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1082.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1082.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1082.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1082.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1082.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1082.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1082.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1082.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1082.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1082.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1082.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1082.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1082.extra 4))⟩, Sum.inl 3)]

private theorem increasing1082 : MostafaCompact.increasing (vertices1082.toList.map (vertexKey code1082)) = true := Eq.refl true

private theorem verticesChecked1082 : (letI := codeOrder code1082; vertexVector code1082.Vertex) = vertices1082 :=
  vertexVector_of_increasing code1082 vertices1082 increasing1082

private theorem edgesChecked1082 : ((orderedEdges code1082) == edges1082) = true := Eq.refl true

private theorem adjRaw1082 : ((predecessorsFrom code1082 vertices1082 edges1082).toList == adj1082.toList) = true := Eq.refl true

private theorem adjChecked1082 : (letI := codeOrder code1082; indexedPredecessors code1082.graph) = adj1082 := by
  rw [← predecessorsFrom_eq, verticesChecked1082, beq_iff_eq.mp edgesChecked1082]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1082)

private theorem serial1082 : serialCode code1082 = [17, 290, 306, 560, 564] := Eq.refl [17, 290, 306, 560, 564]

private theorem decoded1082 : decodeKey 4 [17, 290, 306, 560, 564] = some code1082 := by
  rw [← serial1082]
  exact decodeKey_serial code1082 (by decide) (by decide +kernel)

private def code1083 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 1, 3].get⟩

private def adj1083 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 10], [2, 6], [8, 9, 12], [3, 4], [2, 8], [5, 7], [3, 5], [3, 11], [10, 12], [5, 11]]

private def witness1083 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (5, 3), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1083 : Vector Nat 13 := #v[0, 66, 151, 113, 86, 113, 90, 86, 90, 43, 38, 22, 38]

private theorem bfs1083 : bfsCheck 13 (adjData adj1083) (witnessData witness1083) = true := Eq.refl true

private theorem scores1083 : scoresCheck 13 6 (witnessData witness1083) scaled1083.toList = true := Eq.refl true

private theorem margin1083 : marginCheck 13 (adjData adj1083) scaled1083.toList = true := Eq.refl true

private def vertices1083 : Vector code1083.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1083.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1083.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1083.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1083.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1083.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1083.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1083.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1083.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1083.extra 4))⟩]

private def edges1083 : List (code1083.Vertex × code1083.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1083.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1083.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1083.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1083.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1083.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1083.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1083.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1083.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1083.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1083.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1083.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1083.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1083.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1083.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1083.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1083.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1083.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1083.extra 4))⟩, Sum.inl 3)]

private theorem increasing1083 : MostafaCompact.increasing (vertices1083.toList.map (vertexKey code1083)) = true := Eq.refl true

private theorem verticesChecked1083 : (letI := codeOrder code1083; vertexVector code1083.Vertex) = vertices1083 :=
  vertexVector_of_increasing code1083 vertices1083 increasing1083

private theorem edgesChecked1083 : ((orderedEdges code1083) == edges1083) = true := Eq.refl true

private theorem adjRaw1083 : ((predecessorsFrom code1083 vertices1083 edges1083).toList == adj1083.toList) = true := Eq.refl true

private theorem adjChecked1083 : (letI := codeOrder code1083; indexedPredecessors code1083.graph) = adj1083 := by
  rw [← predecessorsFrom_eq, verticesChecked1083, beq_iff_eq.mp edgesChecked1083]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1083)

private theorem serial1083 : serialCode code1083 = [17, 290, 306, 561, 563] := Eq.refl [17, 290, 306, 561, 563]

private theorem decoded1083 : decodeKey 4 [17, 290, 306, 561, 563] = some code1083 := by
  rw [← serial1083]
  exact decodeKey_serial code1083 (by decide) (by decide +kernel)

private def code1084 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 2, 2].get⟩

private def adj1084 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 11], [2, 6], [8, 10, 12], [3, 4], [2, 8], [5, 7], [3, 10], [5, 9], [3, 12], [5, 11]]

private def witness1084 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (4, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1084 : Vector Nat 13 := #v[0, 22, 52, 34, 30, 34, 30, 30, 30, 10, 10, 10, 10]

private theorem bfs1084 : bfsCheck 13 (adjData adj1084) (witnessData witness1084) = true := Eq.refl true

private theorem scores1084 : scoresCheck 13 2 (witnessData witness1084) scaled1084.toList = true := Eq.refl true

private theorem margin1084 : marginCheck 13 (adjData adj1084) scaled1084.toList = true := Eq.refl true

private def vertices1084 : Vector code1084.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1084.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1084.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1084.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1084.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1084.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1084.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1084.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1084.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1084.extra 4))⟩]

private def edges1084 : List (code1084.Vertex × code1084.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1084.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1084.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1084.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1084.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1084.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1084.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1084.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1084.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1084.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1084.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1084.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1084.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1084.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1084.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1084.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1084.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1084.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1084.extra 4))⟩, Sum.inl 3)]

private theorem increasing1084 : MostafaCompact.increasing (vertices1084.toList.map (vertexKey code1084)) = true := Eq.refl true

private theorem verticesChecked1084 : (letI := codeOrder code1084; vertexVector code1084.Vertex) = vertices1084 :=
  vertexVector_of_increasing code1084 vertices1084 increasing1084

private theorem edgesChecked1084 : ((orderedEdges code1084) == edges1084) = true := Eq.refl true

private theorem adjRaw1084 : ((predecessorsFrom code1084 vertices1084 edges1084).toList == adj1084.toList) = true := Eq.refl true

private theorem adjChecked1084 : (letI := codeOrder code1084; indexedPredecessors code1084.graph) = adj1084 := by
  rw [← predecessorsFrom_eq, verticesChecked1084, beq_iff_eq.mp edgesChecked1084]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1084)

private theorem serial1084 : serialCode code1084 = [17, 290, 306, 562, 562] := Eq.refl [17, 290, 306, 562, 562]

private theorem decoded1084 : decodeKey 4 [17, 290, 306, 562, 562] = some code1084 := by
  rw [← serial1084]
  exact decodeKey_serial code1084 (by decide) (by decide +kernel)

private def code1085 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 0, 3].get⟩

private def adj1085 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 10], [2, 6], [3, 9, 12], [3, 4], [2, 8], [7, 9], [5, 8], [3, 11], [10, 12], [5, 11]]

private def witness1085 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1085 : Vector Nat 13 := #v[0, 22, 50, 46, 35, 38, 37, 22, 23, 25, 12, 2, 8]

private theorem bfs1085 : bfsCheck 13 (adjData adj1085) (witnessData witness1085) = true := Eq.refl true

private theorem scores1085 : scoresCheck 13 2 (witnessData witness1085) scaled1085.toList = true := Eq.refl true

private theorem margin1085 : marginCheck 13 (adjData adj1085) scaled1085.toList = true := Eq.refl true

private def vertices1085 : Vector code1085.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1085.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1085.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1085.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1085.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1085.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1085.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1085.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1085.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1085.extra 4))⟩]

private def edges1085 : List (code1085.Vertex × code1085.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1085.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1085.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1085.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1085.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1085.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1085.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1085.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1085.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1085.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1085.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1085.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1085.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1085.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1085.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1085.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1085.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1085.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1085.extra 4))⟩, Sum.inl 3)]

private theorem increasing1085 : MostafaCompact.increasing (vertices1085.toList.map (vertexKey code1085)) = true := Eq.refl true

private theorem verticesChecked1085 : (letI := codeOrder code1085; vertexVector code1085.Vertex) = vertices1085 :=
  vertexVector_of_increasing code1085 vertices1085 increasing1085

private theorem edgesChecked1085 : ((orderedEdges code1085) == edges1085) = true := Eq.refl true

private theorem adjRaw1085 : ((predecessorsFrom code1085 vertices1085 edges1085).toList == adj1085.toList) = true := Eq.refl true

private theorem adjChecked1085 : (letI := codeOrder code1085; indexedPredecessors code1085.graph) = adj1085 := by
  rw [← predecessorsFrom_eq, verticesChecked1085, beq_iff_eq.mp edgesChecked1085]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1085)

private theorem serial1085 : serialCode code1085 = [17, 290, 307, 560, 563] := Eq.refl [17, 290, 307, 560, 563]

private theorem decoded1085 : decodeKey 4 [17, 290, 307, 560, 563] = some code1085 := by
  rw [← serial1085]
  exact decodeKey_serial code1085 (by decide) (by decide +kernel)

private def code1086 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 1, 2].get⟩

private def adj1086 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [6, 10, 11], [2, 6], [9, 10, 12], [3, 4], [2, 8], [7, 9], [5, 8], [3, 5], [3, 12], [5, 11]]

private def witness1086 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1086 : Vector Nat 13 := #v[0, 22, 53, 36, 34, 28, 34, 27, 26, 26, 12, 9, 7]

private theorem bfs1086 : bfsCheck 13 (adjData adj1086) (witnessData witness1086) = true := Eq.refl true

private theorem scores1086 : scoresCheck 13 2 (witnessData witness1086) scaled1086.toList = true := Eq.refl true

private theorem margin1086 : marginCheck 13 (adjData adj1086) scaled1086.toList = true := Eq.refl true

private def vertices1086 : Vector code1086.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1086.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1086.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1086.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1086.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1086.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1086.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1086.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1086.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1086.extra 4))⟩]

private def edges1086 : List (code1086.Vertex × code1086.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1086.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1086.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1086.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1086.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1086.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1086.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1086.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1086.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1086.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1086.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1086.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1086.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1086.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1086.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1086.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1086.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1086.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1086.extra 4))⟩, Sum.inl 3)]

private theorem increasing1086 : MostafaCompact.increasing (vertices1086.toList.map (vertexKey code1086)) = true := Eq.refl true

private theorem verticesChecked1086 : (letI := codeOrder code1086; vertexVector code1086.Vertex) = vertices1086 :=
  vertexVector_of_increasing code1086 vertices1086 increasing1086

private theorem edgesChecked1086 : ((orderedEdges code1086) == edges1086) = true := Eq.refl true

private theorem adjRaw1086 : ((predecessorsFrom code1086 vertices1086 edges1086).toList == adj1086.toList) = true := Eq.refl true

private theorem adjChecked1086 : (letI := codeOrder code1086; indexedPredecessors code1086.graph) = adj1086 := by
  rw [← predecessorsFrom_eq, verticesChecked1086, beq_iff_eq.mp edgesChecked1086]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1086)

private theorem serial1086 : serialCode code1086 = [17, 290, 307, 561, 562] := Eq.refl [17, 290, 307, 561, 562]

private theorem decoded1086 : decodeKey 4 [17, 290, 307, 561, 562] = some code1086 := by
  rw [← serial1086]
  exact decodeKey_serial code1086 (by decide) (by decide +kernel)

private def code1087 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 4, 0, 2].get⟩

private def adj1087 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 11], [2, 6], [3, 10, 12], [3, 4], [2, 8], [7, 9], [8, 10], [5, 9], [3, 12], [5, 11]]

private def witness1087 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1087 : Vector Nat 13 := #v[0, 22, 54, 42, 38, 32, 38, 24, 22, 22, 22, 6, 4]

private theorem bfs1087 : bfsCheck 13 (adjData adj1087) (witnessData witness1087) = true := Eq.refl true

private theorem scores1087 : scoresCheck 13 2 (witnessData witness1087) scaled1087.toList = true := Eq.refl true

private theorem margin1087 : marginCheck 13 (adjData adj1087) scaled1087.toList = true := Eq.refl true

private def vertices1087 : Vector code1087.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1087.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1087.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1087.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1087.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1087.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1087.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1087.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1087.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1087.extra 4))⟩]

private def edges1087 : List (code1087.Vertex × code1087.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1087.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1087.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1087.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1087.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1087.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1087.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1087.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1087.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1087.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1087.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1087.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1087.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1087.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1087.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1087.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1087.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1087.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1087.extra 4))⟩, Sum.inl 3)]

private theorem increasing1087 : MostafaCompact.increasing (vertices1087.toList.map (vertexKey code1087)) = true := Eq.refl true

private theorem verticesChecked1087 : (letI := codeOrder code1087; vertexVector code1087.Vertex) = vertices1087 :=
  vertexVector_of_increasing code1087 vertices1087 increasing1087

private theorem edgesChecked1087 : ((orderedEdges code1087) == edges1087) = true := Eq.refl true

private theorem adjRaw1087 : ((predecessorsFrom code1087 vertices1087 edges1087).toList == adj1087.toList) = true := Eq.refl true

private theorem adjChecked1087 : (letI := codeOrder code1087; indexedPredecessors code1087.graph) = adj1087 := by
  rw [← predecessorsFrom_eq, verticesChecked1087, beq_iff_eq.mp edgesChecked1087]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1087)

private theorem serial1087 : serialCode code1087 = [17, 290, 308, 560, 562] := Eq.refl [17, 290, 308, 560, 562]

private theorem decoded1087 : decodeKey 4 [17, 290, 308, 560, 562] = some code1087 := by
  rw [← serial1087]
  exact decodeKey_serial code1087 (by decide) (by decide +kernel)

private def code1088 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 4, 1, 1].get⟩

private def adj1088 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 7], [6, 11, 12], [2, 6], [10, 11, 12], [3, 4], [2, 8], [7, 9], [8, 10], [5, 9], [3, 5], [3, 5]]

private def witness1088 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (7, 3), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 3), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 3), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (5, 3), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(7, 3), (6, 3), (5, 3), (2, 2), (4, 2), (0, 1), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 3), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (4, 1), (2, 1), (5, 3), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (5, 3), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1088 : Vector Nat 13 := #v[0, 66, 168, 107, 112, 75, 108, 84, 76, 72, 68, 30, 30]

private theorem bfs1088 : bfsCheck 13 (adjData adj1088) (witnessData witness1088) = true := Eq.refl true

private theorem scores1088 : scoresCheck 13 6 (witnessData witness1088) scaled1088.toList = true := Eq.refl true

private theorem margin1088 : marginCheck 13 (adjData adj1088) scaled1088.toList = true := Eq.refl true

private def vertices1088 : Vector code1088.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1088.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1088.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1088.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1088.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1088.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1088.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1088.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1088.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1088.extra 4))⟩]

private def edges1088 : List (code1088.Vertex × code1088.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1088.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1088.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1088.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1088.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1088.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1088.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1088.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1088.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1088.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1088.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1088.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1088.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1088.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1088.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1088.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1088.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1088.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1088.extra 4))⟩, Sum.inl 3)]

private theorem increasing1088 : MostafaCompact.increasing (vertices1088.toList.map (vertexKey code1088)) = true := Eq.refl true

private theorem verticesChecked1088 : (letI := codeOrder code1088; vertexVector code1088.Vertex) = vertices1088 :=
  vertexVector_of_increasing code1088 vertices1088 increasing1088

private theorem edgesChecked1088 : ((orderedEdges code1088) == edges1088) = true := Eq.refl true

private theorem adjRaw1088 : ((predecessorsFrom code1088 vertices1088 edges1088).toList == adj1088.toList) = true := Eq.refl true

private theorem adjChecked1088 : (letI := codeOrder code1088; indexedPredecessors code1088.graph) = adj1088 := by
  rw [← predecessorsFrom_eq, verticesChecked1088, beq_iff_eq.mp edgesChecked1088]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1088)

private theorem serial1088 : serialCode code1088 = [17, 290, 308, 561, 561] := Eq.refl [17, 290, 308, 561, 561]

private theorem decoded1088 : decodeKey 4 [17, 290, 308, 561, 561] = some code1088 := by
  rw [← serial1088]
  exact decodeKey_serial code1088 (by decide) (by decide +kernel)

private def code1089 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 3, 0, 2].get⟩

private def adj1089 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 8], [5, 7, 11], [2, 6], [3, 10, 12], [4, 7], [3, 6], [2, 9], [8, 10], [5, 9], [3, 12], [5, 11]]

private def witness1089 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 2), (5, 2), (1, 1), (4, 2), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1089 : Vector Nat 13 := #v[0, 22, 52, 34, 30, 34, 30, 30, 30, 30, 30, 4, 4]

private theorem bfs1089 : bfsCheck 13 (adjData adj1089) (witnessData witness1089) = true := Eq.refl true

private theorem scores1089 : scoresCheck 13 2 (witnessData witness1089) scaled1089.toList = true := Eq.refl true

private theorem margin1089 : marginCheck 13 (adjData adj1089) scaled1089.toList = true := Eq.refl true

private def vertices1089 : Vector code1089.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1089.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1089.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1089.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1089.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1089.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1089.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1089.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1089.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1089.extra 4))⟩]

private def edges1089 : List (code1089.Vertex × code1089.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1089.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1089.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1089.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1089.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1089.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1089.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1089.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1089.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1089.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1089.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1089.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1089.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1089.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1089.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1089.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1089.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1089.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1089.extra 4))⟩, Sum.inl 3)]

private theorem increasing1089 : MostafaCompact.increasing (vertices1089.toList.map (vertexKey code1089)) = true := Eq.refl true

private theorem verticesChecked1089 : (letI := codeOrder code1089; vertexVector code1089.Vertex) = vertices1089 :=
  vertexVector_of_increasing code1089 vertices1089 increasing1089

private theorem edgesChecked1089 : ((orderedEdges code1089) == edges1089) = true := Eq.refl true

private theorem adjRaw1089 : ((predecessorsFrom code1089 vertices1089 edges1089).toList == adj1089.toList) = true := Eq.refl true

private theorem adjChecked1089 : (letI := codeOrder code1089; indexedPredecessors code1089.graph) = adj1089 := by
  rw [← predecessorsFrom_eq, verticesChecked1089, beq_iff_eq.mp edgesChecked1089]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1089)

private theorem serial1089 : serialCode code1089 = [17, 291, 307, 560, 562] := Eq.refl [17, 291, 307, 560, 562]

private theorem decoded1089 : decodeKey 4 [17, 291, 307, 560, 562] = some code1089 := by
  rw [← serial1089]
  exact decodeKey_serial code1089 (by decide) (by decide +kernel)

private def code1090 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 3, 1, 1].get⟩

private def adj1090 : Vector (List (Fin 13)) 13 := #v[[1], [0, 2], [1, 4, 8], [7, 11, 12], [2, 6], [10, 11, 12], [4, 7], [3, 6], [2, 9], [8, 10], [5, 9], [3, 5], [3, 5]]

private def witness1090 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 2), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (5, 3), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 3), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 2), (5, 3), (0, 1), (4, 2), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (4, 1), (5, 3), (4, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 3), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 3), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (4, 1), (1, 1), (5, 3), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1090 : Vector Nat 13 := #v[0, 66, 164, 87, 96, 87, 92, 88, 96, 92, 88, 26, 26]

private theorem bfs1090 : bfsCheck 13 (adjData adj1090) (witnessData witness1090) = true := Eq.refl true

private theorem scores1090 : scoresCheck 13 6 (witnessData witness1090) scaled1090.toList = true := Eq.refl true

private theorem margin1090 : marginCheck 13 (adjData adj1090) scaled1090.toList = true := Eq.refl true

private def vertices1090 : Vector code1090.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1090.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1090.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1090.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1090.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1090.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1090.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1090.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1090.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1090.extra 4))⟩]

private def edges1090 : List (code1090.Vertex × code1090.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1090.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1090.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1090.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1090.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1090.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1090.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1090.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1090.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1090.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1090.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1090.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1090.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1090.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1090.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1090.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1090.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1090.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1090.extra 4))⟩, Sum.inl 3)]

private theorem increasing1090 : MostafaCompact.increasing (vertices1090.toList.map (vertexKey code1090)) = true := Eq.refl true

private theorem verticesChecked1090 : (letI := codeOrder code1090; vertexVector code1090.Vertex) = vertices1090 :=
  vertexVector_of_increasing code1090 vertices1090 increasing1090

private theorem edgesChecked1090 : ((orderedEdges code1090) == edges1090) = true := Eq.refl true

private theorem adjRaw1090 : ((predecessorsFrom code1090 vertices1090 edges1090).toList == adj1090.toList) = true := Eq.refl true

private theorem adjChecked1090 : (letI := codeOrder code1090; indexedPredecessors code1090.graph) = adj1090 := by
  rw [← predecessorsFrom_eq, verticesChecked1090, beq_iff_eq.mp edgesChecked1090]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1090)

private theorem serial1090 : serialCode code1090 = [17, 291, 307, 561, 561] := Eq.refl [17, 291, 307, 561, 561]

private theorem decoded1090 : decodeKey 4 [17, 291, 307, 561, 561] = some code1090 := by
  rw [← serial1090]
  exact decodeKey_serial code1090 (by decide) (by decide +kernel)

private def code1091 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 0, 7].get⟩

private def adj1091 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6], [2, 4, 12], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [5, 11]]

private def witness1091 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1091 : Vector Nat 13 := #v[0, 22, 54, 40, 40, 40, 32, 24, 16, 12, 16, 24, 32]

private theorem bfs1091 : bfsCheck 13 (adjData adj1091) (witnessData witness1091) = true := Eq.refl true

private theorem scores1091 : scoresCheck 13 2 (witnessData witness1091) scaled1091.toList = true := Eq.refl true

private theorem margin1091 : marginCheck 13 (adjData adj1091) scaled1091.toList = true := Eq.refl true

private def vertices1091 : Vector code1091.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1091.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1091.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1091.extra 4))⟩]

private def edges1091 : List (code1091.Vertex × code1091.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1091.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1091.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1091.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1091.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1091.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1091.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1091.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1091.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1091.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1091.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1091.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1091.extra 4))⟩, Sum.inl 3)]

private theorem increasing1091 : MostafaCompact.increasing (vertices1091.toList.map (vertexKey code1091)) = true := Eq.refl true

private theorem verticesChecked1091 : (letI := codeOrder code1091; vertexVector code1091.Vertex) = vertices1091 :=
  vertexVector_of_increasing code1091 vertices1091 increasing1091

private theorem edgesChecked1091 : ((orderedEdges code1091) == edges1091) = true := Eq.refl true

private theorem adjRaw1091 : ((predecessorsFrom code1091 vertices1091 edges1091).toList == adj1091.toList) = true := Eq.refl true

private theorem adjChecked1091 : (letI := codeOrder code1091; indexedPredecessors code1091.graph) = adj1091 := by
  rw [← predecessorsFrom_eq, verticesChecked1091, beq_iff_eq.mp edgesChecked1091]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1091)

private theorem serial1091 : serialCode code1091 = [18, 288, 304, 560, 567] := Eq.refl [18, 288, 304, 560, 567]

private theorem decoded1091 : decodeKey 4 [18, 288, 304, 560, 567] = some code1091 := by
  rw [← serial1091]
  exact decodeKey_serial code1091 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1080).take 12 = [[17, 289, 309, 560, 562], [17, 289, 309, 561, 561], [17, 290, 306, 560, 564], [17, 290, 306, 561, 563], [17, 290, 306, 562, 562], [17, 290, 307, 560, 563], [17, 290, 307, 561, 562], [17, 290, 308, 560, 562], [17, 290, 308, 561, 561], [17, 291, 307, 560, 562], [17, 291, 307, 561, 561], [18, 288, 304, 560, 567]] :=
  Eq.refl [[17, 289, 309, 560, 562], [17, 289, 309, 561, 561], [17, 290, 306, 560, 564], [17, 290, 306, 561, 563], [17, 290, 306, 562, 562], [17, 290, 307, 560, 563], [17, 290, 307, 561, 562], [17, 290, 308, 560, 562], [17, 290, 308, 561, 561], [17, 291, 307, 560, 562], [17, 291, 307, 561, 561], [18, 288, 304, 560, 567]]

theorem slice1080 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1080 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1080 (MostafaFinal.strict_of_compact code1080 adj1080 witness1080
    scaled1080 2 adjChecked1080.symm bfs1080 scores1080 margin1080)
  (scoresOn_cons decoded1081 (MostafaFinal.strict_of_compact code1081 adj1081 witness1081
    scaled1081 6 adjChecked1081.symm bfs1081 scores1081 margin1081)
  (scoresOn_cons decoded1082 (MostafaFinal.strict_of_compact code1082 adj1082 witness1082
    scaled1082 2 adjChecked1082.symm bfs1082 scores1082 margin1082)
  (scoresOn_cons decoded1083 (MostafaFinal.strict_of_compact code1083 adj1083 witness1083
    scaled1083 6 adjChecked1083.symm bfs1083 scores1083 margin1083)
  (scoresOn_cons decoded1084 (MostafaFinal.strict_of_compact code1084 adj1084 witness1084
    scaled1084 2 adjChecked1084.symm bfs1084 scores1084 margin1084)
  (scoresOn_cons decoded1085 (MostafaFinal.strict_of_compact code1085 adj1085 witness1085
    scaled1085 2 adjChecked1085.symm bfs1085 scores1085 margin1085)
  (scoresOn_cons decoded1086 (MostafaFinal.strict_of_compact code1086 adj1086 witness1086
    scaled1086 2 adjChecked1086.symm bfs1086 scores1086 margin1086)
  (scoresOn_cons decoded1087 (MostafaFinal.strict_of_compact code1087 adj1087 witness1087
    scaled1087 2 adjChecked1087.symm bfs1087 scores1087 margin1087)
  (scoresOn_cons decoded1088 (MostafaFinal.strict_of_compact code1088 adj1088 witness1088
    scaled1088 6 adjChecked1088.symm bfs1088 scores1088 margin1088)
  (scoresOn_cons decoded1089 (MostafaFinal.strict_of_compact code1089 adj1089 witness1089
    scaled1089 2 adjChecked1089.symm bfs1089 scores1089 margin1089)
  (scoresOn_cons decoded1090 (MostafaFinal.strict_of_compact code1090 adj1090 witness1090
    scaled1090 6 adjChecked1090.symm bfs1090 scores1090 margin1090)
  (scoresOn_cons decoded1091 (MostafaFinal.strict_of_compact code1091 adj1091 witness1091
    scaled1091 2 adjChecked1091.symm bfs1091 scores1091 margin1091)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1080N12Extra
