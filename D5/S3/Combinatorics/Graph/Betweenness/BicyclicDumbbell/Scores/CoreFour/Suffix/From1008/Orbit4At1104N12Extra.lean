/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1104N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1104 through 1115. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1104N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1104 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 2, 2].get⟩

private def adj1104 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 11], [8, 10, 12], [2, 7], [6, 8], [5, 7], [4, 10], [5, 9], [4, 12], [5, 11]]

private def witness1104 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 3), (4, 1), (5, 1), (6, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 3), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 3), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 3), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(7, 3), (6, 3), (4, 3), (5, 3), (3, 2), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 3), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1104 : Vector Nat 13 := #v[0, 66, 200, 120, 148, 64, 70, 52, 44, 49, 31, 49, 31]

private theorem bfs1104 : bfsCheck 13 (adjData adj1104) (witnessData witness1104) = true := Eq.refl true

private theorem scores1104 : scoresCheck 13 6 (witnessData witness1104) scaled1104.toList = true := Eq.refl true

private theorem margin1104 : marginCheck 13 (adjData adj1104) scaled1104.toList = true := Eq.refl true

private def vertices1104 : Vector code1104.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1104.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1104.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1104.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1104.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1104.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1104.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1104.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1104.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1104.extra 4))⟩]

private def edges1104 : List (code1104.Vertex × code1104.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1104.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1104.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1104.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1104.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1104.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1104.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1104.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1104.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1104.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1104.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1104.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1104.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1104.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1104.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1104.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1104.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1104.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1104.extra 4))⟩, Sum.inl 3)]

private theorem increasing1104 : MostafaCompact.increasing (vertices1104.toList.map (vertexKey code1104)) = true := Eq.refl true

private theorem verticesChecked1104 : (letI := codeOrder code1104; vertexVector code1104.Vertex) = vertices1104 :=
  vertexVector_of_increasing code1104 vertices1104 increasing1104

private theorem edgesChecked1104 : ((orderedEdges code1104) == edges1104) = true := Eq.refl true

private theorem adjRaw1104 : ((predecessorsFrom code1104 vertices1104 edges1104).toList == adj1104.toList) = true := Eq.refl true

private theorem adjChecked1104 : (letI := codeOrder code1104; indexedPredecessors code1104.graph) = adj1104 := by
  rw [← predecessorsFrom_eq, verticesChecked1104, beq_iff_eq.mp edgesChecked1104]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1104)

private theorem serial1104 : serialCode code1104 = [18, 288, 307, 562, 562] := Eq.refl [18, 288, 307, 562, 562]

private theorem decoded1104 : decodeKey 4 [18, 288, 307, 562, 562] = some code1104 := by
  rw [← serial1104]
  exact decodeKey_serial code1104 (by decide) (by decide +kernel)

private def code1105 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 0, 3].get⟩

private def adj1105 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 10], [4, 9, 12], [2, 7], [6, 8], [7, 9], [5, 8], [4, 11], [10, 12], [5, 11]]

private def witness1105 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1105 : Vector Nat 13 := #v[0, 22, 69, 40, 57, 39, 21, 12, 9, 15, 13, 2, 7]

private theorem bfs1105 : bfsCheck 13 (adjData adj1105) (witnessData witness1105) = true := Eq.refl true

private theorem scores1105 : scoresCheck 13 2 (witnessData witness1105) scaled1105.toList = true := Eq.refl true

private theorem margin1105 : marginCheck 13 (adjData adj1105) scaled1105.toList = true := Eq.refl true

private def vertices1105 : Vector code1105.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1105.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1105.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1105.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1105.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1105.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1105.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1105.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1105.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1105.extra 4))⟩]

private def edges1105 : List (code1105.Vertex × code1105.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1105.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1105.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1105.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1105.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1105.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1105.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1105.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1105.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1105.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1105.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1105.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1105.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1105.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1105.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1105.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1105.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1105.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1105.extra 4))⟩, Sum.inl 3)]

private theorem increasing1105 : MostafaCompact.increasing (vertices1105.toList.map (vertexKey code1105)) = true := Eq.refl true

private theorem verticesChecked1105 : (letI := codeOrder code1105; vertexVector code1105.Vertex) = vertices1105 :=
  vertexVector_of_increasing code1105 vertices1105 increasing1105

private theorem edgesChecked1105 : ((orderedEdges code1105) == edges1105) = true := Eq.refl true

private theorem adjRaw1105 : ((predecessorsFrom code1105 vertices1105 edges1105).toList == adj1105.toList) = true := Eq.refl true

private theorem adjChecked1105 : (letI := codeOrder code1105; indexedPredecessors code1105.graph) = adj1105 := by
  rw [← predecessorsFrom_eq, verticesChecked1105, beq_iff_eq.mp edgesChecked1105]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1105)

private theorem serial1105 : serialCode code1105 = [18, 288, 308, 560, 563] := Eq.refl [18, 288, 308, 560, 563]

private theorem decoded1105 : decodeKey 4 [18, 288, 308, 560, 563] = some code1105 := by
  rw [← serial1105]
  exact decodeKey_serial code1105 (by decide) (by decide +kernel)

private def code1106 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 1, 2].get⟩

private def adj1106 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 11], [9, 10, 12], [2, 7], [6, 8], [7, 9], [5, 8], [4, 5], [4, 12], [5, 11]]

private def witness1106 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (5, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1106 : Vector Nat 13 := #v[0, 22, 69, 40, 48, 24, 26, 18, 14, 15, 18, 12, 6]

private theorem bfs1106 : bfsCheck 13 (adjData adj1106) (witnessData witness1106) = true := Eq.refl true

private theorem scores1106 : scoresCheck 13 2 (witnessData witness1106) scaled1106.toList = true := Eq.refl true

private theorem margin1106 : marginCheck 13 (adjData adj1106) scaled1106.toList = true := Eq.refl true

private def vertices1106 : Vector code1106.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1106.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1106.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1106.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1106.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1106.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1106.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1106.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1106.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1106.extra 4))⟩]

private def edges1106 : List (code1106.Vertex × code1106.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1106.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1106.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1106.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1106.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1106.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1106.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1106.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1106.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1106.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1106.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1106.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1106.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1106.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1106.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1106.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1106.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1106.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1106.extra 4))⟩, Sum.inl 3)]

private theorem increasing1106 : MostafaCompact.increasing (vertices1106.toList.map (vertexKey code1106)) = true := Eq.refl true

private theorem verticesChecked1106 : (letI := codeOrder code1106; vertexVector code1106.Vertex) = vertices1106 :=
  vertexVector_of_increasing code1106 vertices1106 increasing1106

private theorem edgesChecked1106 : ((orderedEdges code1106) == edges1106) = true := Eq.refl true

private theorem adjRaw1106 : ((predecessorsFrom code1106 vertices1106 edges1106).toList == adj1106.toList) = true := Eq.refl true

private theorem adjChecked1106 : (letI := codeOrder code1106; indexedPredecessors code1106.graph) = adj1106 := by
  rw [← predecessorsFrom_eq, verticesChecked1106, beq_iff_eq.mp edgesChecked1106]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1106)

private theorem serial1106 : serialCode code1106 = [18, 288, 308, 561, 562] := Eq.refl [18, 288, 308, 561, 562]

private theorem decoded1106 : decodeKey 4 [18, 288, 308, 561, 562] = some code1106 := by
  rw [← serial1106]
  exact decodeKey_serial code1106 (by decide) (by decide +kernel)

private def code1107 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 5, 0, 2].get⟩

private def adj1107 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 11], [4, 10, 12], [2, 7], [6, 8], [7, 9], [8, 10], [5, 9], [4, 12], [5, 11]]

private def witness1107 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1107 : Vector Nat 13 := #v[0, 66, 213, 120, 155, 110, 84, 56, 38, 39, 60, 20, 11]

private theorem bfs1107 : bfsCheck 13 (adjData adj1107) (witnessData witness1107) = true := Eq.refl true

private theorem scores1107 : scoresCheck 13 6 (witnessData witness1107) scaled1107.toList = true := Eq.refl true

private theorem margin1107 : marginCheck 13 (adjData adj1107) scaled1107.toList = true := Eq.refl true

private def vertices1107 : Vector code1107.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1107.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1107.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1107.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1107.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1107.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1107.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1107.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1107.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1107.extra 4))⟩]

private def edges1107 : List (code1107.Vertex × code1107.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1107.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1107.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1107.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1107.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1107.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1107.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1107.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1107.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1107.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1107.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1107.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1107.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1107.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1107.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1107.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1107.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1107.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1107.extra 4))⟩, Sum.inl 3)]

private theorem increasing1107 : MostafaCompact.increasing (vertices1107.toList.map (vertexKey code1107)) = true := Eq.refl true

private theorem verticesChecked1107 : (letI := codeOrder code1107; vertexVector code1107.Vertex) = vertices1107 :=
  vertexVector_of_increasing code1107 vertices1107 increasing1107

private theorem edgesChecked1107 : ((orderedEdges code1107) == edges1107) = true := Eq.refl true

private theorem adjRaw1107 : ((predecessorsFrom code1107 vertices1107 edges1107).toList == adj1107.toList) = true := Eq.refl true

private theorem adjChecked1107 : (letI := codeOrder code1107; indexedPredecessors code1107.graph) = adj1107 := by
  rw [← predecessorsFrom_eq, verticesChecked1107, beq_iff_eq.mp edgesChecked1107]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1107)

private theorem serial1107 : serialCode code1107 = [18, 288, 309, 560, 562] := Eq.refl [18, 288, 309, 560, 562]

private theorem decoded1107 : decodeKey 4 [18, 288, 309, 560, 562] = some code1107 := by
  rw [← serial1107]
  exact decodeKey_serial code1107 (by decide) (by decide +kernel)

private def code1108 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 5, 1, 1].get⟩

private def adj1108 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 12], [10, 11, 12], [2, 7], [6, 8], [7, 9], [8, 11], [4, 5], [5, 9], [4, 5]]

private def witness1108 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (7, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (6, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled1108 : Vector Nat 13 := #v[0, 22, 70, 40, 43, 25, 32, 24, 18, 14, 12, 16, 12]

private theorem bfs1108 : bfsCheck 13 (adjData adj1108) (witnessData witness1108) = true := Eq.refl true

private theorem scores1108 : scoresCheck 13 2 (witnessData witness1108) scaled1108.toList = true := Eq.refl true

private theorem margin1108 : marginCheck 13 (adjData adj1108) scaled1108.toList = true := Eq.refl true

private def vertices1108 : Vector code1108.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1108.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1108.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1108.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1108.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1108.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1108.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1108.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1108.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1108.extra 4))⟩]

private def edges1108 : List (code1108.Vertex × code1108.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1108.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1108.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1108.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1108.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1108.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1108.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1108.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1108.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1108.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1108.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1108.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1108.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1108.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1108.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1108.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1108.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1108.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1108.extra 4))⟩, Sum.inl 3)]

private theorem increasing1108 : MostafaCompact.increasing (vertices1108.toList.map (vertexKey code1108)) = true := Eq.refl true

private theorem verticesChecked1108 : (letI := codeOrder code1108; vertexVector code1108.Vertex) = vertices1108 :=
  vertexVector_of_increasing code1108 vertices1108 increasing1108

private theorem edgesChecked1108 : ((orderedEdges code1108) == edges1108) = true := Eq.refl true

private theorem adjRaw1108 : ((predecessorsFrom code1108 vertices1108 edges1108).toList == adj1108.toList) = true := Eq.refl true

private theorem adjChecked1108 : (letI := codeOrder code1108; indexedPredecessors code1108.graph) = adj1108 := by
  rw [← predecessorsFrom_eq, verticesChecked1108, beq_iff_eq.mp edgesChecked1108]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1108)

private theorem serial1108 : serialCode code1108 = [18, 288, 309, 561, 561] := Eq.refl [18, 288, 309, 561, 561]

private theorem decoded1108 : decodeKey 4 [18, 288, 309, 561, 561] = some code1108 := by
  rw [← serial1108]
  exact decodeKey_serial code1108 (by decide) (by decide +kernel)

private def code1109 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 0, 5].get⟩

private def adj1109 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 7, 12], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [6, 11]]

private def witness1109 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1109 : Vector Nat 13 := #v[0, 22, 56, 40, 42, 28, 42, 28, 24, 12, 6, 12, 24]

private theorem bfs1109 : bfsCheck 13 (adjData adj1109) (witnessData witness1109) = true := Eq.refl true

private theorem scores1109 : scoresCheck 13 2 (witnessData witness1109) scaled1109.toList = true := Eq.refl true

private theorem margin1109 : marginCheck 13 (adjData adj1109) scaled1109.toList = true := Eq.refl true

private def vertices1109 : Vector code1109.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1109.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1109.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1109.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1109.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1109.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1109.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1109.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1109.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1109.extra 4))⟩]

private def edges1109 : List (code1109.Vertex × code1109.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1109.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1109.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1109.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1109.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1109.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1109.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1109.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1109.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1109.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1109.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1109.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1109.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1109.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1109.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1109.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1109.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1109.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1109.extra 4))⟩, Sum.inl 3)]

private theorem increasing1109 : MostafaCompact.increasing (vertices1109.toList.map (vertexKey code1109)) = true := Eq.refl true

private theorem verticesChecked1109 : (letI := codeOrder code1109; vertexVector code1109.Vertex) = vertices1109 :=
  vertexVector_of_increasing code1109 vertices1109 increasing1109

private theorem edgesChecked1109 : ((orderedEdges code1109) == edges1109) = true := Eq.refl true

private theorem adjRaw1109 : ((predecessorsFrom code1109 vertices1109 edges1109).toList == adj1109.toList) = true := Eq.refl true

private theorem adjChecked1109 : (letI := codeOrder code1109; indexedPredecessors code1109.graph) = adj1109 := by
  rw [← predecessorsFrom_eq, verticesChecked1109, beq_iff_eq.mp edgesChecked1109]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1109)

private theorem serial1109 : serialCode code1109 = [18, 289, 305, 560, 565] := Eq.refl [18, 289, 305, 560, 565]

private theorem decoded1109 : decodeKey 4 [18, 289, 305, 560, 565] = some code1109 := by
  rw [← serial1109]
  exact decodeKey_serial code1109 (by decide) (by decide +kernel)

private def code1110 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 1, 4].get⟩

private def adj1110 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [7, 8, 12], [2, 6], [4, 6], [4, 10], [9, 11], [10, 12], [6, 11]]

private def witness1110 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1110 : Vector Nat 13 := #v[0, 22, 60, 40, 38, 30, 38, 30, 10, 18, 8, 8, 18]

private theorem bfs1110 : bfsCheck 13 (adjData adj1110) (witnessData witness1110) = true := Eq.refl true

private theorem scores1110 : scoresCheck 13 2 (witnessData witness1110) scaled1110.toList = true := Eq.refl true

private theorem margin1110 : marginCheck 13 (adjData adj1110) scaled1110.toList = true := Eq.refl true

private def vertices1110 : Vector code1110.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1110.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1110.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1110.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1110.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1110.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1110.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1110.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1110.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1110.extra 4))⟩]

private def edges1110 : List (code1110.Vertex × code1110.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1110.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1110.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1110.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1110.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1110.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1110.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1110.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1110.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1110.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1110.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1110.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1110.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1110.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1110.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1110.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1110.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1110.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1110.extra 4))⟩, Sum.inl 3)]

private theorem increasing1110 : MostafaCompact.increasing (vertices1110.toList.map (vertexKey code1110)) = true := Eq.refl true

private theorem verticesChecked1110 : (letI := codeOrder code1110; vertexVector code1110.Vertex) = vertices1110 :=
  vertexVector_of_increasing code1110 vertices1110 increasing1110

private theorem edgesChecked1110 : ((orderedEdges code1110) == edges1110) = true := Eq.refl true

private theorem adjRaw1110 : ((predecessorsFrom code1110 vertices1110 edges1110).toList == adj1110.toList) = true := Eq.refl true

private theorem adjChecked1110 : (letI := codeOrder code1110; indexedPredecessors code1110.graph) = adj1110 := by
  rw [← predecessorsFrom_eq, verticesChecked1110, beq_iff_eq.mp edgesChecked1110]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1110)

private theorem serial1110 : serialCode code1110 = [18, 289, 305, 561, 564] := Eq.refl [18, 289, 305, 561, 564]

private theorem decoded1110 : decodeKey 4 [18, 289, 305, 561, 564] = some code1110 := by
  rw [← serial1110]
  exact decodeKey_serial code1110 (by decide) (by decide +kernel)

private def code1111 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 2, 3].get⟩

private def adj1111 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 10], [2, 4], [7, 9, 12], [2, 6], [4, 9], [6, 8], [4, 11], [10, 12], [6, 11]]

private def witness1111 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1111 : Vector Nat 13 := #v[0, 22, 62, 40, 36, 31, 36, 31, 8, 8, 13, 8, 13]

private theorem bfs1111 : bfsCheck 13 (adjData adj1111) (witnessData witness1111) = true := Eq.refl true

private theorem scores1111 : scoresCheck 13 2 (witnessData witness1111) scaled1111.toList = true := Eq.refl true

private theorem margin1111 : marginCheck 13 (adjData adj1111) scaled1111.toList = true := Eq.refl true

private def vertices1111 : Vector code1111.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1111.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1111.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1111.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1111.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1111.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1111.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1111.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1111.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1111.extra 4))⟩]

private def edges1111 : List (code1111.Vertex × code1111.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1111.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1111.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1111.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1111.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1111.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1111.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1111.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1111.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1111.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1111.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1111.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1111.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1111.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1111.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1111.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1111.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1111.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1111.extra 4))⟩, Sum.inl 3)]

private theorem increasing1111 : MostafaCompact.increasing (vertices1111.toList.map (vertexKey code1111)) = true := Eq.refl true

private theorem verticesChecked1111 : (letI := codeOrder code1111; vertexVector code1111.Vertex) = vertices1111 :=
  vertexVector_of_increasing code1111 vertices1111 increasing1111

private theorem edgesChecked1111 : ((orderedEdges code1111) == edges1111) = true := Eq.refl true

private theorem adjRaw1111 : ((predecessorsFrom code1111 vertices1111 edges1111).toList == adj1111.toList) = true := Eq.refl true

private theorem adjChecked1111 : (letI := codeOrder code1111; indexedPredecessors code1111.graph) = adj1111 := by
  rw [← predecessorsFrom_eq, verticesChecked1111, beq_iff_eq.mp edgesChecked1111]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1111)

private theorem serial1111 : serialCode code1111 = [18, 289, 305, 562, 563] := Eq.refl [18, 289, 305, 562, 563]

private theorem decoded1111 : decodeKey 4 [18, 289, 305, 562, 563] = some code1111 := by
  rw [← serial1111]
  exact decodeKey_serial code1111 (by decide) (by decide +kernel)

private def code1112 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 0, 4].get⟩

private def adj1112 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 8, 12], [2, 8], [6, 7], [4, 10], [9, 11], [10, 12], [6, 11]]

private def witness1112 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 2), (5, 3), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 3), (7, 3), (5, 3), (6, 3), (3, 2), (4, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1112 : Vector Nat 13 := #v[0, 66, 179, 120, 152, 120, 116, 59, 60, 60, 23, 17, 48]

private theorem bfs1112 : bfsCheck 13 (adjData adj1112) (witnessData witness1112) = true := Eq.refl true

private theorem scores1112 : scoresCheck 13 6 (witnessData witness1112) scaled1112.toList = true := Eq.refl true

private theorem margin1112 : marginCheck 13 (adjData adj1112) scaled1112.toList = true := Eq.refl true

private def vertices1112 : Vector code1112.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1112.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1112.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1112.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1112.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1112.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1112.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1112.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1112.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1112.extra 4))⟩]

private def edges1112 : List (code1112.Vertex × code1112.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1112.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1112.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1112.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1112.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1112.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1112.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1112.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1112.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1112.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1112.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1112.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1112.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1112.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1112.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1112.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1112.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1112.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1112.extra 4))⟩, Sum.inl 3)]

private theorem increasing1112 : MostafaCompact.increasing (vertices1112.toList.map (vertexKey code1112)) = true := Eq.refl true

private theorem verticesChecked1112 : (letI := codeOrder code1112; vertexVector code1112.Vertex) = vertices1112 :=
  vertexVector_of_increasing code1112 vertices1112 increasing1112

private theorem edgesChecked1112 : ((orderedEdges code1112) == edges1112) = true := Eq.refl true

private theorem adjRaw1112 : ((predecessorsFrom code1112 vertices1112 edges1112).toList == adj1112.toList) = true := Eq.refl true

private theorem adjChecked1112 : (letI := codeOrder code1112; indexedPredecessors code1112.graph) = adj1112 := by
  rw [← predecessorsFrom_eq, verticesChecked1112, beq_iff_eq.mp edgesChecked1112]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1112)

private theorem serial1112 : serialCode code1112 = [18, 289, 306, 560, 564] := Eq.refl [18, 289, 306, 560, 564]

private theorem decoded1112 : decodeKey 4 [18, 289, 306, 560, 564] = some code1112 := by
  rw [← serial1112]
  exact decodeKey_serial code1112 (by decide) (by decide +kernel)

private def code1113 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 1, 3].get⟩

private def adj1113 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 10], [2, 4], [8, 9, 12], [2, 8], [6, 7], [4, 6], [4, 11], [10, 12], [6, 11]]

private def witness1113 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 2), (4, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1113 : Vector Nat 13 := #v[0, 22, 62, 40, 41, 36, 29, 26, 24, 10, 15, 6, 9]

private theorem bfs1113 : bfsCheck 13 (adjData adj1113) (witnessData witness1113) = true := Eq.refl true

private theorem scores1113 : scoresCheck 13 2 (witnessData witness1113) scaled1113.toList = true := Eq.refl true

private theorem margin1113 : marginCheck 13 (adjData adj1113) scaled1113.toList = true := Eq.refl true

private def vertices1113 : Vector code1113.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1113.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1113.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1113.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1113.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1113.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1113.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1113.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1113.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1113.extra 4))⟩]

private def edges1113 : List (code1113.Vertex × code1113.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1113.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1113.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1113.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1113.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1113.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1113.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1113.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1113.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1113.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1113.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1113.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1113.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1113.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1113.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1113.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1113.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1113.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1113.extra 4))⟩, Sum.inl 3)]

private theorem increasing1113 : MostafaCompact.increasing (vertices1113.toList.map (vertexKey code1113)) = true := Eq.refl true

private theorem verticesChecked1113 : (letI := codeOrder code1113; vertexVector code1113.Vertex) = vertices1113 :=
  vertexVector_of_increasing code1113 vertices1113 increasing1113

private theorem edgesChecked1113 : ((orderedEdges code1113) == edges1113) = true := Eq.refl true

private theorem adjRaw1113 : ((predecessorsFrom code1113 vertices1113 edges1113).toList == adj1113.toList) = true := Eq.refl true

private theorem adjChecked1113 : (letI := codeOrder code1113; indexedPredecessors code1113.graph) = adj1113 := by
  rw [← predecessorsFrom_eq, verticesChecked1113, beq_iff_eq.mp edgesChecked1113]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1113)

private theorem serial1113 : serialCode code1113 = [18, 289, 306, 561, 563] := Eq.refl [18, 289, 306, 561, 563]

private theorem decoded1113 : decodeKey 4 [18, 289, 306, 561, 563] = some code1113 := by
  rw [← serial1113]
  exact decodeKey_serial code1113 (by decide) (by decide +kernel)

private def code1114 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 2, 2].get⟩

private def adj1114 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 11], [2, 4], [8, 10, 12], [2, 8], [6, 7], [4, 10], [6, 9], [4, 12], [6, 11]]

private def witness1114 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 3), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 3), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (4, 3), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 3), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1114 : Vector Nat 13 := #v[0, 66, 190, 120, 118, 110, 82, 82, 74, 34, 25, 34, 25]

private theorem bfs1114 : bfsCheck 13 (adjData adj1114) (witnessData witness1114) = true := Eq.refl true

private theorem scores1114 : scoresCheck 13 6 (witnessData witness1114) scaled1114.toList = true := Eq.refl true

private theorem margin1114 : marginCheck 13 (adjData adj1114) scaled1114.toList = true := Eq.refl true

private def vertices1114 : Vector code1114.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1114.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1114.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1114.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1114.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1114.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1114.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1114.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1114.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1114.extra 4))⟩]

private def edges1114 : List (code1114.Vertex × code1114.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1114.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1114.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1114.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1114.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1114.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1114.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1114.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1114.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1114.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1114.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1114.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1114.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1114.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1114.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1114.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1114.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1114.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1114.extra 4))⟩, Sum.inl 3)]

private theorem increasing1114 : MostafaCompact.increasing (vertices1114.toList.map (vertexKey code1114)) = true := Eq.refl true

private theorem verticesChecked1114 : (letI := codeOrder code1114; vertexVector code1114.Vertex) = vertices1114 :=
  vertexVector_of_increasing code1114 vertices1114 increasing1114

private theorem edgesChecked1114 : ((orderedEdges code1114) == edges1114) = true := Eq.refl true

private theorem adjRaw1114 : ((predecessorsFrom code1114 vertices1114 edges1114).toList == adj1114.toList) = true := Eq.refl true

private theorem adjChecked1114 : (letI := codeOrder code1114; indexedPredecessors code1114.graph) = adj1114 := by
  rw [← predecessorsFrom_eq, verticesChecked1114, beq_iff_eq.mp edgesChecked1114]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1114)

private theorem serial1114 : serialCode code1114 = [18, 289, 306, 562, 562] := Eq.refl [18, 289, 306, 562, 562]

private theorem decoded1114 : decodeKey 4 [18, 289, 306, 562, 562] = some code1114 := by
  rw [← serial1114]
  exact decodeKey_serial code1114 (by decide) (by decide +kernel)

private def code1115 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 0, 3].get⟩

private def adj1115 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 10], [2, 4], [4, 9, 12], [2, 8], [7, 9], [6, 8], [4, 11], [10, 12], [6, 11]]

private def witness1115 : Vector (Vector (ℕ × ℕ) 13) 13 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1115 : Vector Nat 13 := #v[0, 22, 63, 40, 51, 45, 33, 18, 15, 15, 13, 2, 7]

private theorem bfs1115 : bfsCheck 13 (adjData adj1115) (witnessData witness1115) = true := Eq.refl true

private theorem scores1115 : scoresCheck 13 2 (witnessData witness1115) scaled1115.toList = true := Eq.refl true

private theorem margin1115 : marginCheck 13 (adjData adj1115) scaled1115.toList = true := Eq.refl true

private def vertices1115 : Vector code1115.Vertex 13 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1115.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1115.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1115.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1115.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1115.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1115.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1115.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1115.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1115.extra 4))⟩]

private def edges1115 : List (code1115.Vertex × code1115.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1115.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1115.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1115.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1115.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1115.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1115.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1115.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1115.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1115.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1115.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1115.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1115.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1115.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1115.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1115.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1115.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1115.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1115.extra 4))⟩, Sum.inl 3)]

private theorem increasing1115 : MostafaCompact.increasing (vertices1115.toList.map (vertexKey code1115)) = true := Eq.refl true

private theorem verticesChecked1115 : (letI := codeOrder code1115; vertexVector code1115.Vertex) = vertices1115 :=
  vertexVector_of_increasing code1115 vertices1115 increasing1115

private theorem edgesChecked1115 : ((orderedEdges code1115) == edges1115) = true := Eq.refl true

private theorem adjRaw1115 : ((predecessorsFrom code1115 vertices1115 edges1115).toList == adj1115.toList) = true := Eq.refl true

private theorem adjChecked1115 : (letI := codeOrder code1115; indexedPredecessors code1115.graph) = adj1115 := by
  rw [← predecessorsFrom_eq, verticesChecked1115, beq_iff_eq.mp edgesChecked1115]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1115)

private theorem serial1115 : serialCode code1115 = [18, 289, 307, 560, 563] := Eq.refl [18, 289, 307, 560, 563]

private theorem decoded1115 : decodeKey 4 [18, 289, 307, 560, 563] = some code1115 := by
  rw [← serial1115]
  exact decodeKey_serial code1115 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1104).take 12 = [[18, 288, 307, 562, 562], [18, 288, 308, 560, 563], [18, 288, 308, 561, 562], [18, 288, 309, 560, 562], [18, 288, 309, 561, 561], [18, 289, 305, 560, 565], [18, 289, 305, 561, 564], [18, 289, 305, 562, 563], [18, 289, 306, 560, 564], [18, 289, 306, 561, 563], [18, 289, 306, 562, 562], [18, 289, 307, 560, 563]] :=
  Eq.refl [[18, 288, 307, 562, 562], [18, 288, 308, 560, 563], [18, 288, 308, 561, 562], [18, 288, 309, 560, 562], [18, 288, 309, 561, 561], [18, 289, 305, 560, 565], [18, 289, 305, 561, 564], [18, 289, 305, 562, 563], [18, 289, 306, 560, 564], [18, 289, 306, 561, 563], [18, 289, 306, 562, 562], [18, 289, 307, 560, 563]]

theorem slice1104 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1104 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1104 (MostafaFinal.strict_of_compact code1104 adj1104 witness1104
    scaled1104 6 adjChecked1104.symm bfs1104 scores1104 margin1104)
  (scoresOn_cons decoded1105 (MostafaFinal.strict_of_compact code1105 adj1105 witness1105
    scaled1105 2 adjChecked1105.symm bfs1105 scores1105 margin1105)
  (scoresOn_cons decoded1106 (MostafaFinal.strict_of_compact code1106 adj1106 witness1106
    scaled1106 2 adjChecked1106.symm bfs1106 scores1106 margin1106)
  (scoresOn_cons decoded1107 (MostafaFinal.strict_of_compact code1107 adj1107 witness1107
    scaled1107 6 adjChecked1107.symm bfs1107 scores1107 margin1107)
  (scoresOn_cons decoded1108 (MostafaFinal.strict_of_compact code1108 adj1108 witness1108
    scaled1108 2 adjChecked1108.symm bfs1108 scores1108 margin1108)
  (scoresOn_cons decoded1109 (MostafaFinal.strict_of_compact code1109 adj1109 witness1109
    scaled1109 2 adjChecked1109.symm bfs1109 scores1109 margin1109)
  (scoresOn_cons decoded1110 (MostafaFinal.strict_of_compact code1110 adj1110 witness1110
    scaled1110 2 adjChecked1110.symm bfs1110 scores1110 margin1110)
  (scoresOn_cons decoded1111 (MostafaFinal.strict_of_compact code1111 adj1111 witness1111
    scaled1111 2 adjChecked1111.symm bfs1111 scores1111 margin1111)
  (scoresOn_cons decoded1112 (MostafaFinal.strict_of_compact code1112 adj1112 witness1112
    scaled1112 6 adjChecked1112.symm bfs1112 scores1112 margin1112)
  (scoresOn_cons decoded1113 (MostafaFinal.strict_of_compact code1113 adj1113 witness1113
    scaled1113 2 adjChecked1113.symm bfs1113 scores1113 margin1113)
  (scoresOn_cons decoded1114 (MostafaFinal.strict_of_compact code1114 adj1114 witness1114
    scaled1114 6 adjChecked1114.symm bfs1114 scores1114 margin1114)
  (scoresOn_cons decoded1115 (MostafaFinal.strict_of_compact code1115 adj1115 witness1115
    scaled1115 2 adjChecked1115.symm bfs1115 scores1115 margin1115)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1104N12Extra
