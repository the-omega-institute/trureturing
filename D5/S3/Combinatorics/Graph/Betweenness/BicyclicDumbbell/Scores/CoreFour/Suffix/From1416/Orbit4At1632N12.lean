/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1632N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1632 through 1643. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1632N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1632 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 2, 6].get⟩

private def adj1632 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 8, 14], [2, 5], [4, 8], [5, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1632 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 3), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 3), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1632 : Vector Nat 15 := #v[0, 78, 237, 144, 188, 152, 111, 48, 39, 117, 85, 57, 48, 67, 99]

private theorem bfs1632 : bfsCheck 15 (adjData adj1632) (witnessData witness1632) = true := Eq.refl true

private theorem scores1632 : scoresCheck 15 6 (witnessData witness1632) scaled1632.toList = true := Eq.refl true

private theorem margin1632 : marginCheck 15 (adjData adj1632) scaled1632.toList = true := Eq.refl true

private def vertices1632 : Vector code1632.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1632.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1632.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1632.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1632.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1632.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1632.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1632.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1632.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1632.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1632.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1632.extra 4))⟩]

private def edges1632 : List (code1632.Vertex × code1632.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1632.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1632.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1632.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1632.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1632.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1632.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1632.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1632.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1632.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1632.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1632.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1632.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1632.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1632.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1632.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1632.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1632.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1632.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1632.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1632.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1632.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1632.extra 4))⟩, Sum.inl 3)]

private theorem increasing1632 : MostafaCompact.increasing (vertices1632.toList.map (vertexKey code1632)) = true := Eq.refl true

private theorem verticesChecked1632 : (letI := codeOrder code1632; vertexVector code1632.Vertex) = vertices1632 :=
  vertexVector_of_increasing code1632 vertices1632 increasing1632

private theorem edgesChecked1632 : ((orderedEdges code1632) == edges1632) = true := Eq.refl true

private theorem adjRaw1632 : ((predecessorsFrom code1632 vertices1632 edges1632).toList == adj1632.toList) = true := Eq.refl true

private theorem adjChecked1632 : (letI := codeOrder code1632; indexedPredecessors code1632.graph) = adj1632 := by
  rw [← predecessorsFrom_eq, verticesChecked1632, beq_iff_eq.mp edgesChecked1632]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1632)

private theorem serial1632 : serialCode code1632 = [18, 288, 305, 562, 566] := Eq.refl [18, 288, 305, 562, 566]

private theorem decoded1632 : decodeKey 4 [18, 288, 305, 562, 566] = some code1632 := by
  rw [← serial1632]
  exact decodeKey_serial code1632 (by decide) (by decide +kernel)

private def code1633 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 3, 5].get⟩

private def adj1633 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 10], [6, 9, 14], [2, 5], [4, 8], [7, 9], [5, 8], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1633 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1633 : Vector Nat 15 := #v[0, 26, 80, 48, 63, 51, 38, 20, 12, 14, 33, 22, 14, 16, 27]

private theorem bfs1633 : bfsCheck 15 (adjData adj1633) (witnessData witness1633) = true := Eq.refl true

private theorem scores1633 : scoresCheck 15 2 (witnessData witness1633) scaled1633.toList = true := Eq.refl true

private theorem margin1633 : marginCheck 15 (adjData adj1633) scaled1633.toList = true := Eq.refl true

private def vertices1633 : Vector code1633.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1633.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1633.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1633.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1633.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1633.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1633.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1633.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1633.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1633.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1633.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1633.extra 4))⟩]

private def edges1633 : List (code1633.Vertex × code1633.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1633.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1633.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1633.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1633.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1633.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1633.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1633.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1633.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1633.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1633.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1633.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1633.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1633.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1633.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1633.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1633.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1633.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1633.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1633.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1633.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1633.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1633.extra 4))⟩, Sum.inl 3)]

private theorem increasing1633 : MostafaCompact.increasing (vertices1633.toList.map (vertexKey code1633)) = true := Eq.refl true

private theorem verticesChecked1633 : (letI := codeOrder code1633; vertexVector code1633.Vertex) = vertices1633 :=
  vertexVector_of_increasing code1633 vertices1633 increasing1633

private theorem edgesChecked1633 : ((orderedEdges code1633) == edges1633) = true := Eq.refl true

private theorem adjRaw1633 : ((predecessorsFrom code1633 vertices1633 edges1633).toList == adj1633.toList) = true := Eq.refl true

private theorem adjChecked1633 : (letI := codeOrder code1633; indexedPredecessors code1633.graph) = adj1633 := by
  rw [← predecessorsFrom_eq, verticesChecked1633, beq_iff_eq.mp edgesChecked1633]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1633)

private theorem serial1633 : serialCode code1633 = [18, 288, 305, 563, 565] := Eq.refl [18, 288, 305, 563, 565]

private theorem decoded1633 : decodeKey 4 [18, 288, 305, 563, 565] = some code1633 := by
  rw [← serial1633]
  exact decodeKey_serial code1633 (by decide) (by decide +kernel)

private def code1634 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 4, 4].get⟩

private def adj1634 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 11], [6, 10, 14], [2, 5], [4, 8], [7, 9], [8, 10], [5, 9], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1634 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1634 : Vector Nat 15 := #v[0, 78, 244, 144, 194, 158, 118, 80, 49, 40, 62, 80, 49, 40, 62]

private theorem bfs1634 : bfsCheck 15 (adjData adj1634) (witnessData witness1634) = true := Eq.refl true

private theorem scores1634 : scoresCheck 15 6 (witnessData witness1634) scaled1634.toList = true := Eq.refl true

private theorem margin1634 : marginCheck 15 (adjData adj1634) scaled1634.toList = true := Eq.refl true

private def vertices1634 : Vector code1634.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1634.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1634.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1634.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1634.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1634.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1634.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1634.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1634.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1634.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1634.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1634.extra 4))⟩]

private def edges1634 : List (code1634.Vertex × code1634.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1634.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1634.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1634.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1634.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1634.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1634.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1634.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1634.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1634.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1634.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1634.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1634.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1634.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1634.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1634.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1634.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1634.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1634.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1634.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1634.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1634.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1634.extra 4))⟩, Sum.inl 3)]

private theorem increasing1634 : MostafaCompact.increasing (vertices1634.toList.map (vertexKey code1634)) = true := Eq.refl true

private theorem verticesChecked1634 : (letI := codeOrder code1634; vertexVector code1634.Vertex) = vertices1634 :=
  vertexVector_of_increasing code1634 vertices1634 increasing1634

private theorem edgesChecked1634 : ((orderedEdges code1634) == edges1634) = true := Eq.refl true

private theorem adjRaw1634 : ((predecessorsFrom code1634 vertices1634 edges1634).toList == adj1634.toList) = true := Eq.refl true

private theorem adjChecked1634 : (letI := codeOrder code1634; indexedPredecessors code1634.graph) = adj1634 := by
  rw [← predecessorsFrom_eq, verticesChecked1634, beq_iff_eq.mp edgesChecked1634]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1634)

private theorem serial1634 : serialCode code1634 = [18, 288, 305, 564, 564] := Eq.refl [18, 288, 305, 564, 564]

private theorem decoded1634 : decodeKey 4 [18, 288, 305, 564, 564] = some code1634 := by
  rw [← serial1634]
  exact decodeKey_serial code1634 (by decide) (by decide +kernel)

private def code1635 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 0, 7].get⟩

private def adj1635 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 7, 14], [2, 7], [5, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1635 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (4, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1635 : Vector Nat 15 := #v[0, 26, 75, 48, 89, 59, 8, 9, 45, 33, 21, 12, 15, 27, 39]

private theorem bfs1635 : bfsCheck 15 (adjData adj1635) (witnessData witness1635) = true := Eq.refl true

private theorem scores1635 : scoresCheck 15 2 (witnessData witness1635) scaled1635.toList = true := Eq.refl true

private theorem margin1635 : marginCheck 15 (adjData adj1635) scaled1635.toList = true := Eq.refl true

private def vertices1635 : Vector code1635.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1635.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1635.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1635.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1635.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1635.extra 4))⟩]

private def edges1635 : List (code1635.Vertex × code1635.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1635.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1635.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1635.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1635.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1635.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1635.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1635.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1635.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1635.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1635.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1635.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1635.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1635.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1635.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1635.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1635.extra 4))⟩, Sum.inl 3)]

private theorem increasing1635 : MostafaCompact.increasing (vertices1635.toList.map (vertexKey code1635)) = true := Eq.refl true

private theorem verticesChecked1635 : (letI := codeOrder code1635; vertexVector code1635.Vertex) = vertices1635 :=
  vertexVector_of_increasing code1635 vertices1635 increasing1635

private theorem edgesChecked1635 : ((orderedEdges code1635) == edges1635) = true := Eq.refl true

private theorem adjRaw1635 : ((predecessorsFrom code1635 vertices1635 edges1635).toList == adj1635.toList) = true := Eq.refl true

private theorem adjChecked1635 : (letI := codeOrder code1635; indexedPredecessors code1635.graph) = adj1635 := by
  rw [← predecessorsFrom_eq, verticesChecked1635, beq_iff_eq.mp edgesChecked1635]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1635)

private theorem serial1635 : serialCode code1635 = [18, 288, 306, 560, 567] := Eq.refl [18, 288, 306, 560, 567]

private theorem decoded1635 : decodeKey 4 [18, 288, 306, 560, 567] = some code1635 := by
  rw [← serial1635]
  exact decodeKey_serial code1635 (by decide) (by decide +kernel)

private def code1636 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 1, 6].get⟩

private def adj1636 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [7, 8, 14], [2, 7], [5, 6], [4, 5], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1636 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1636 : Vector Nat 15 := #v[0, 26, 78, 48, 75, 48, 23, 21, 27, 42, 30, 20, 14, 18, 30]

private theorem bfs1636 : bfsCheck 15 (adjData adj1636) (witnessData witness1636) = true := Eq.refl true

private theorem scores1636 : scoresCheck 15 2 (witnessData witness1636) scaled1636.toList = true := Eq.refl true

private theorem margin1636 : marginCheck 15 (adjData adj1636) scaled1636.toList = true := Eq.refl true

private def vertices1636 : Vector code1636.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1636.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1636.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1636.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1636.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1636.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1636.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1636.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1636.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1636.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1636.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1636.extra 4))⟩]

private def edges1636 : List (code1636.Vertex × code1636.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1636.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1636.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1636.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1636.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1636.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1636.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1636.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1636.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1636.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1636.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1636.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1636.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1636.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1636.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1636.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1636.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1636.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1636.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1636.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1636.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1636.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1636.extra 4))⟩, Sum.inl 3)]

private theorem increasing1636 : MostafaCompact.increasing (vertices1636.toList.map (vertexKey code1636)) = true := Eq.refl true

private theorem verticesChecked1636 : (letI := codeOrder code1636; vertexVector code1636.Vertex) = vertices1636 :=
  vertexVector_of_increasing code1636 vertices1636 increasing1636

private theorem edgesChecked1636 : ((orderedEdges code1636) == edges1636) = true := Eq.refl true

private theorem adjRaw1636 : ((predecessorsFrom code1636 vertices1636 edges1636).toList == adj1636.toList) = true := Eq.refl true

private theorem adjChecked1636 : (letI := codeOrder code1636; indexedPredecessors code1636.graph) = adj1636 := by
  rw [← predecessorsFrom_eq, verticesChecked1636, beq_iff_eq.mp edgesChecked1636]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1636)

private theorem serial1636 : serialCode code1636 = [18, 288, 306, 561, 566] := Eq.refl [18, 288, 306, 561, 566]

private theorem decoded1636 : decodeKey 4 [18, 288, 306, 561, 566] = some code1636 := by
  rw [← serial1636]
  exact decodeKey_serial code1636 (by decide) (by decide +kernel)

private def code1637 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 2, 5].get⟩

private def adj1637 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 10], [7, 9, 14], [2, 7], [5, 6], [4, 9], [5, 8], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1637 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (5, 2), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1637 : Vector Nat 15 := #v[0, 26, 80, 48, 66, 42, 33, 29, 20, 14, 36, 25, 17, 16, 24]

private theorem bfs1637 : bfsCheck 15 (adjData adj1637) (witnessData witness1637) = true := Eq.refl true

private theorem scores1637 : scoresCheck 15 2 (witnessData witness1637) scaled1637.toList = true := Eq.refl true

private theorem margin1637 : marginCheck 15 (adjData adj1637) scaled1637.toList = true := Eq.refl true

private def vertices1637 : Vector code1637.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1637.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1637.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1637.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1637.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1637.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1637.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1637.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1637.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1637.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1637.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1637.extra 4))⟩]

private def edges1637 : List (code1637.Vertex × code1637.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1637.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1637.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1637.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1637.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1637.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1637.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1637.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1637.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1637.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1637.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1637.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1637.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1637.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1637.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1637.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1637.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1637.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1637.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1637.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1637.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1637.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1637.extra 4))⟩, Sum.inl 3)]

private theorem increasing1637 : MostafaCompact.increasing (vertices1637.toList.map (vertexKey code1637)) = true := Eq.refl true

private theorem verticesChecked1637 : (letI := codeOrder code1637; vertexVector code1637.Vertex) = vertices1637 :=
  vertexVector_of_increasing code1637 vertices1637 increasing1637

private theorem edgesChecked1637 : ((orderedEdges code1637) == edges1637) = true := Eq.refl true

private theorem adjRaw1637 : ((predecessorsFrom code1637 vertices1637 edges1637).toList == adj1637.toList) = true := Eq.refl true

private theorem adjChecked1637 : (letI := codeOrder code1637; indexedPredecessors code1637.graph) = adj1637 := by
  rw [← predecessorsFrom_eq, verticesChecked1637, beq_iff_eq.mp edgesChecked1637]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1637)

private theorem serial1637 : serialCode code1637 = [18, 288, 306, 562, 565] := Eq.refl [18, 288, 306, 562, 565]

private theorem decoded1637 : decodeKey 4 [18, 288, 306, 562, 565] = some code1637 := by
  rw [← serial1637]
  exact decodeKey_serial code1637 (by decide) (by decide +kernel)

private def code1638 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 3, 4].get⟩

private def adj1638 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 11], [7, 10, 14], [2, 7], [5, 6], [4, 9], [8, 10], [5, 9], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1638 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1638 : Vector Nat 15 := #v[0, 26, 81, 48, 66, 42, 34, 30, 24, 16, 15, 30, 20, 14, 18]

private theorem bfs1638 : bfsCheck 15 (adjData adj1638) (witnessData witness1638) = true := Eq.refl true

private theorem scores1638 : scoresCheck 15 2 (witnessData witness1638) scaled1638.toList = true := Eq.refl true

private theorem margin1638 : marginCheck 15 (adjData adj1638) scaled1638.toList = true := Eq.refl true

private def vertices1638 : Vector code1638.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1638.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1638.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1638.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1638.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1638.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1638.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1638.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1638.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1638.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1638.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1638.extra 4))⟩]

private def edges1638 : List (code1638.Vertex × code1638.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1638.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1638.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1638.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1638.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1638.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1638.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1638.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1638.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1638.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1638.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1638.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1638.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1638.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1638.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1638.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1638.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1638.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1638.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1638.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1638.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1638.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1638.extra 4))⟩, Sum.inl 3)]

private theorem increasing1638 : MostafaCompact.increasing (vertices1638.toList.map (vertexKey code1638)) = true := Eq.refl true

private theorem verticesChecked1638 : (letI := codeOrder code1638; vertexVector code1638.Vertex) = vertices1638 :=
  vertexVector_of_increasing code1638 vertices1638 increasing1638

private theorem edgesChecked1638 : ((orderedEdges code1638) == edges1638) = true := Eq.refl true

private theorem adjRaw1638 : ((predecessorsFrom code1638 vertices1638 edges1638).toList == adj1638.toList) = true := Eq.refl true

private theorem adjChecked1638 : (letI := codeOrder code1638; indexedPredecessors code1638.graph) = adj1638 := by
  rw [← predecessorsFrom_eq, verticesChecked1638, beq_iff_eq.mp edgesChecked1638]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1638)

private theorem serial1638 : serialCode code1638 = [18, 288, 306, 563, 564] := Eq.refl [18, 288, 306, 563, 564]

private theorem decoded1638 : decodeKey 4 [18, 288, 306, 563, 564] = some code1638 := by
  rw [← serial1638]
  exact decodeKey_serial code1638 (by decide) (by decide +kernel)

private def code1639 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 0, 6].get⟩

private def adj1639 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 8, 14], [2, 7], [6, 8], [5, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1639 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 2), (5, 1), (6, 3), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (3, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1639 : Vector Nat 15 := #v[0, 78, 246, 144, 269, 188, 47, 29, 48, 120, 78, 41, 32, 60, 102]

private theorem bfs1639 : bfsCheck 15 (adjData adj1639) (witnessData witness1639) = true := Eq.refl true

private theorem scores1639 : scoresCheck 15 6 (witnessData witness1639) scaled1639.toList = true := Eq.refl true

private theorem margin1639 : marginCheck 15 (adjData adj1639) scaled1639.toList = true := Eq.refl true

private def vertices1639 : Vector code1639.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1639.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1639.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1639.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1639.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1639.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1639.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1639.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1639.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1639.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1639.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1639.extra 4))⟩]

private def edges1639 : List (code1639.Vertex × code1639.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1639.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1639.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1639.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1639.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1639.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1639.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1639.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1639.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1639.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1639.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1639.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1639.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1639.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1639.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1639.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1639.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1639.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1639.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1639.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1639.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1639.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1639.extra 4))⟩, Sum.inl 3)]

private theorem increasing1639 : MostafaCompact.increasing (vertices1639.toList.map (vertexKey code1639)) = true := Eq.refl true

private theorem verticesChecked1639 : (letI := codeOrder code1639; vertexVector code1639.Vertex) = vertices1639 :=
  vertexVector_of_increasing code1639 vertices1639 increasing1639

private theorem edgesChecked1639 : ((orderedEdges code1639) == edges1639) = true := Eq.refl true

private theorem adjRaw1639 : ((predecessorsFrom code1639 vertices1639 edges1639).toList == adj1639.toList) = true := Eq.refl true

private theorem adjChecked1639 : (letI := codeOrder code1639; indexedPredecessors code1639.graph) = adj1639 := by
  rw [← predecessorsFrom_eq, verticesChecked1639, beq_iff_eq.mp edgesChecked1639]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1639)

private theorem serial1639 : serialCode code1639 = [18, 288, 307, 560, 566] := Eq.refl [18, 288, 307, 560, 566]

private theorem decoded1639 : decodeKey 4 [18, 288, 307, 560, 566] = some code1639 := by
  rw [← serial1639]
  exact decodeKey_serial code1639 (by decide) (by decide +kernel)

private def code1640 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 1, 5].get⟩

private def adj1640 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 10], [8, 9, 14], [2, 7], [6, 8], [5, 7], [4, 5], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1640 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1640 : Vector Nat 15 := #v[0, 26, 82, 48, 80, 47, 22, 16, 16, 34, 36, 23, 14, 14, 24]

private theorem bfs1640 : bfsCheck 15 (adjData adj1640) (witnessData witness1640) = true := Eq.refl true

private theorem scores1640 : scoresCheck 15 2 (witnessData witness1640) scaled1640.toList = true := Eq.refl true

private theorem margin1640 : marginCheck 15 (adjData adj1640) scaled1640.toList = true := Eq.refl true

private def vertices1640 : Vector code1640.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1640.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1640.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1640.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1640.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1640.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1640.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1640.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1640.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1640.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1640.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1640.extra 4))⟩]

private def edges1640 : List (code1640.Vertex × code1640.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1640.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1640.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1640.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1640.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1640.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1640.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1640.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1640.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1640.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1640.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1640.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1640.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1640.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1640.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1640.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1640.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1640.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1640.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1640.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1640.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1640.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1640.extra 4))⟩, Sum.inl 3)]

private theorem increasing1640 : MostafaCompact.increasing (vertices1640.toList.map (vertexKey code1640)) = true := Eq.refl true

private theorem verticesChecked1640 : (letI := codeOrder code1640; vertexVector code1640.Vertex) = vertices1640 :=
  vertexVector_of_increasing code1640 vertices1640 increasing1640

private theorem edgesChecked1640 : ((orderedEdges code1640) == edges1640) = true := Eq.refl true

private theorem adjRaw1640 : ((predecessorsFrom code1640 vertices1640 edges1640).toList == adj1640.toList) = true := Eq.refl true

private theorem adjChecked1640 : (letI := codeOrder code1640; indexedPredecessors code1640.graph) = adj1640 := by
  rw [← predecessorsFrom_eq, verticesChecked1640, beq_iff_eq.mp edgesChecked1640]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1640)

private theorem serial1640 : serialCode code1640 = [18, 288, 307, 561, 565] := Eq.refl [18, 288, 307, 561, 565]

private theorem decoded1640 : decodeKey 4 [18, 288, 307, 561, 565] = some code1640 := by
  rw [← serial1640]
  exact decodeKey_serial code1640 (by decide) (by decide +kernel)

private def code1641 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 2, 4].get⟩

private def adj1641 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 11], [8, 10, 14], [2, 7], [6, 8], [5, 7], [4, 10], [5, 9], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1641 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 1), (8, 3)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 3), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 3), (7, 3), (5, 3), (6, 3), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1641 : Vector Nat 15 := #v[0, 78, 251, 144, 215, 116, 91, 73, 68, 79, 61, 95, 64, 46, 53]

private theorem bfs1641 : bfsCheck 15 (adjData adj1641) (witnessData witness1641) = true := Eq.refl true

private theorem scores1641 : scoresCheck 15 6 (witnessData witness1641) scaled1641.toList = true := Eq.refl true

private theorem margin1641 : marginCheck 15 (adjData adj1641) scaled1641.toList = true := Eq.refl true

private def vertices1641 : Vector code1641.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1641.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1641.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1641.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1641.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1641.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1641.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1641.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1641.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1641.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1641.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1641.extra 4))⟩]

private def edges1641 : List (code1641.Vertex × code1641.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1641.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1641.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1641.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1641.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1641.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1641.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1641.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1641.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1641.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1641.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1641.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1641.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1641.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1641.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1641.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1641.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1641.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1641.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1641.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1641.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1641.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1641.extra 4))⟩, Sum.inl 3)]

private theorem increasing1641 : MostafaCompact.increasing (vertices1641.toList.map (vertexKey code1641)) = true := Eq.refl true

private theorem verticesChecked1641 : (letI := codeOrder code1641; vertexVector code1641.Vertex) = vertices1641 :=
  vertexVector_of_increasing code1641 vertices1641 increasing1641

private theorem edgesChecked1641 : ((orderedEdges code1641) == edges1641) = true := Eq.refl true

private theorem adjRaw1641 : ((predecessorsFrom code1641 vertices1641 edges1641).toList == adj1641.toList) = true := Eq.refl true

private theorem adjChecked1641 : (letI := codeOrder code1641; indexedPredecessors code1641.graph) = adj1641 := by
  rw [← predecessorsFrom_eq, verticesChecked1641, beq_iff_eq.mp edgesChecked1641]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1641)

private theorem serial1641 : serialCode code1641 = [18, 288, 307, 562, 564] := Eq.refl [18, 288, 307, 562, 564]

private theorem decoded1641 : decodeKey 4 [18, 288, 307, 562, 564] = some code1641 := by
  rw [← serial1641]
  exact decodeKey_serial code1641 (by decide) (by decide +kernel)

private def code1642 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 3, 3].get⟩

private def adj1642 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 12], [8, 11, 14], [2, 7], [6, 8], [5, 7], [4, 10], [9, 11], [5, 10], [4, 13], [12, 14], [5, 13]]

private def witness1642 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 1), (5, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1642 : Vector Nat 15 := #v[0, 26, 84, 48, 69, 33, 32, 26, 24, 27, 19, 15, 27, 19, 15]

private theorem bfs1642 : bfsCheck 15 (adjData adj1642) (witnessData witness1642) = true := Eq.refl true

private theorem scores1642 : scoresCheck 15 2 (witnessData witness1642) scaled1642.toList = true := Eq.refl true

private theorem margin1642 : marginCheck 15 (adjData adj1642) scaled1642.toList = true := Eq.refl true

private def vertices1642 : Vector code1642.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1642.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1642.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1642.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1642.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1642.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1642.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1642.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1642.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1642.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1642.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1642.extra 4))⟩]

private def edges1642 : List (code1642.Vertex × code1642.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1642.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1642.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1642.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1642.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1642.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1642.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1642.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1642.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1642.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1642.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1642.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1642.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1642.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1642.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1642.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1642.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1642.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1642.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1642.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1642.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1642.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1642.extra 4))⟩, Sum.inl 3)]

private theorem increasing1642 : MostafaCompact.increasing (vertices1642.toList.map (vertexKey code1642)) = true := Eq.refl true

private theorem verticesChecked1642 : (letI := codeOrder code1642; vertexVector code1642.Vertex) = vertices1642 :=
  vertexVector_of_increasing code1642 vertices1642 increasing1642

private theorem edgesChecked1642 : ((orderedEdges code1642) == edges1642) = true := Eq.refl true

private theorem adjRaw1642 : ((predecessorsFrom code1642 vertices1642 edges1642).toList == adj1642.toList) = true := Eq.refl true

private theorem adjChecked1642 : (letI := codeOrder code1642; indexedPredecessors code1642.graph) = adj1642 := by
  rw [← predecessorsFrom_eq, verticesChecked1642, beq_iff_eq.mp edgesChecked1642]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1642)

private theorem serial1642 : serialCode code1642 = [18, 288, 307, 563, 563] := Eq.refl [18, 288, 307, 563, 563]

private theorem decoded1642 : decodeKey 4 [18, 288, 307, 563, 563] = some code1642 := by
  rw [← serial1642]
  exact decodeKey_serial code1642 (by decide) (by decide +kernel)

private def code1643 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 0, 5].get⟩

private def adj1643 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 10], [4, 9, 14], [2, 7], [6, 8], [7, 9], [5, 8], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1643 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1643 : Vector Nat 15 := #v[0, 26, 87, 48, 87, 63, 23, 12, 11, 21, 33, 17, 6, 11, 27]

private theorem bfs1643 : bfsCheck 15 (adjData adj1643) (witnessData witness1643) = true := Eq.refl true

private theorem scores1643 : scoresCheck 15 2 (witnessData witness1643) scaled1643.toList = true := Eq.refl true

private theorem margin1643 : marginCheck 15 (adjData adj1643) scaled1643.toList = true := Eq.refl true

private def vertices1643 : Vector code1643.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1643.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1643.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1643.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1643.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1643.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1643.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1643.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1643.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1643.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1643.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1643.extra 4))⟩]

private def edges1643 : List (code1643.Vertex × code1643.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1643.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1643.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1643.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1643.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1643.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1643.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1643.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1643.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1643.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1643.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1643.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1643.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1643.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1643.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1643.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1643.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1643.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1643.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1643.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1643.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1643.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1643.extra 4))⟩, Sum.inl 3)]

private theorem increasing1643 : MostafaCompact.increasing (vertices1643.toList.map (vertexKey code1643)) = true := Eq.refl true

private theorem verticesChecked1643 : (letI := codeOrder code1643; vertexVector code1643.Vertex) = vertices1643 :=
  vertexVector_of_increasing code1643 vertices1643 increasing1643

private theorem edgesChecked1643 : ((orderedEdges code1643) == edges1643) = true := Eq.refl true

private theorem adjRaw1643 : ((predecessorsFrom code1643 vertices1643 edges1643).toList == adj1643.toList) = true := Eq.refl true

private theorem adjChecked1643 : (letI := codeOrder code1643; indexedPredecessors code1643.graph) = adj1643 := by
  rw [← predecessorsFrom_eq, verticesChecked1643, beq_iff_eq.mp edgesChecked1643]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1643)

private theorem serial1643 : serialCode code1643 = [18, 288, 308, 560, 565] := Eq.refl [18, 288, 308, 560, 565]

private theorem decoded1643 : decodeKey 4 [18, 288, 308, 560, 565] = some code1643 := by
  rw [← serial1643]
  exact decodeKey_serial code1643 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1632).take 12 = [[18, 288, 305, 562, 566], [18, 288, 305, 563, 565], [18, 288, 305, 564, 564], [18, 288, 306, 560, 567], [18, 288, 306, 561, 566], [18, 288, 306, 562, 565], [18, 288, 306, 563, 564], [18, 288, 307, 560, 566], [18, 288, 307, 561, 565], [18, 288, 307, 562, 564], [18, 288, 307, 563, 563], [18, 288, 308, 560, 565]] :=
  Eq.refl [[18, 288, 305, 562, 566], [18, 288, 305, 563, 565], [18, 288, 305, 564, 564], [18, 288, 306, 560, 567], [18, 288, 306, 561, 566], [18, 288, 306, 562, 565], [18, 288, 306, 563, 564], [18, 288, 307, 560, 566], [18, 288, 307, 561, 565], [18, 288, 307, 562, 564], [18, 288, 307, 563, 563], [18, 288, 308, 560, 565]]

theorem slice1632 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1632 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1632 (MostafaFinal.strict_of_compact code1632 adj1632 witness1632
    scaled1632 6 adjChecked1632.symm bfs1632 scores1632 margin1632)
  (scoresOn_cons decoded1633 (MostafaFinal.strict_of_compact code1633 adj1633 witness1633
    scaled1633 2 adjChecked1633.symm bfs1633 scores1633 margin1633)
  (scoresOn_cons decoded1634 (MostafaFinal.strict_of_compact code1634 adj1634 witness1634
    scaled1634 6 adjChecked1634.symm bfs1634 scores1634 margin1634)
  (scoresOn_cons decoded1635 (MostafaFinal.strict_of_compact code1635 adj1635 witness1635
    scaled1635 2 adjChecked1635.symm bfs1635 scores1635 margin1635)
  (scoresOn_cons decoded1636 (MostafaFinal.strict_of_compact code1636 adj1636 witness1636
    scaled1636 2 adjChecked1636.symm bfs1636 scores1636 margin1636)
  (scoresOn_cons decoded1637 (MostafaFinal.strict_of_compact code1637 adj1637 witness1637
    scaled1637 2 adjChecked1637.symm bfs1637 scores1637 margin1637)
  (scoresOn_cons decoded1638 (MostafaFinal.strict_of_compact code1638 adj1638 witness1638
    scaled1638 2 adjChecked1638.symm bfs1638 scores1638 margin1638)
  (scoresOn_cons decoded1639 (MostafaFinal.strict_of_compact code1639 adj1639 witness1639
    scaled1639 6 adjChecked1639.symm bfs1639 scores1639 margin1639)
  (scoresOn_cons decoded1640 (MostafaFinal.strict_of_compact code1640 adj1640 witness1640
    scaled1640 2 adjChecked1640.symm bfs1640 scores1640 margin1640)
  (scoresOn_cons decoded1641 (MostafaFinal.strict_of_compact code1641 adj1641 witness1641
    scaled1641 6 adjChecked1641.symm bfs1641 scores1641 margin1641)
  (scoresOn_cons decoded1642 (MostafaFinal.strict_of_compact code1642 adj1642 witness1642
    scaled1642 2 adjChecked1642.symm bfs1642 scores1642 margin1642)
  (scoresOn_cons decoded1643 (MostafaFinal.strict_of_compact code1643 adj1643 witness1643
    scaled1643 2 adjChecked1643.symm bfs1643 scores1643 margin1643)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1632N12
