/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1692N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1692 through 1703. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1692N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1692 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 2, 5].get⟩

private def adj1692 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 10], [7, 9, 14], [2, 3], [2, 5], [4, 9], [5, 8], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1692 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (4, 2), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1692 : Vector Nat 15 := #v[0, 26, 90, 48, 62, 46, 66, 38, 14, 10, 34, 22, 12, 14, 26]

private theorem bfs1692 : bfsCheck 15 (adjData adj1692) (witnessData witness1692) = true := Eq.refl true

private theorem scores1692 : scoresCheck 15 2 (witnessData witness1692) scaled1692.toList = true := Eq.refl true

private theorem margin1692 : marginCheck 15 (adjData adj1692) scaled1692.toList = true := Eq.refl true

private def vertices1692 : Vector code1692.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1692.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1692.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1692.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1692.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1692.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1692.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1692.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1692.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1692.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1692.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1692.extra 4))⟩]

private def edges1692 : List (code1692.Vertex × code1692.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1692.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1692.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1692.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1692.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1692.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1692.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1692.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1692.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1692.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1692.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1692.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1692.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1692.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1692.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1692.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1692.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1692.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1692.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1692.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1692.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1692.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1692.extra 4))⟩, Sum.inl 3)]

private theorem increasing1692 : MostafaCompact.increasing (vertices1692.toList.map (vertexKey code1692)) = true := Eq.refl true

private theorem verticesChecked1692 : (letI := codeOrder code1692; vertexVector code1692.Vertex) = vertices1692 :=
  vertexVector_of_increasing code1692 vertices1692 increasing1692

private theorem edgesChecked1692 : ((orderedEdges code1692) == edges1692) = true := Eq.refl true

private theorem adjRaw1692 : ((predecessorsFrom code1692 vertices1692 edges1692).toList == adj1692.toList) = true := Eq.refl true

private theorem adjChecked1692 : (letI := codeOrder code1692; indexedPredecessors code1692.graph) = adj1692 := by
  rw [← predecessorsFrom_eq, verticesChecked1692, beq_iff_eq.mp edgesChecked1692]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1692)

private theorem serial1692 : serialCode code1692 = [19, 288, 305, 562, 565] := Eq.refl [19, 288, 305, 562, 565]

private theorem decoded1692 : decodeKey 4 [19, 288, 305, 562, 565] = some code1692 := by
  rw [← serial1692]
  exact decodeKey_serial code1692 (by decide) (by decide +kernel)

private def code1693 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 3, 4].get⟩

private def adj1693 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 11], [7, 10, 14], [2, 3], [2, 5], [4, 9], [8, 10], [5, 9], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1693 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (4, 2), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (2, 1), (5, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1693 : Vector Nat 15 := #v[0, 26, 91, 48, 63, 47, 66, 39, 20, 10, 12, 27, 15, 11, 19]

private theorem bfs1693 : bfsCheck 15 (adjData adj1693) (witnessData witness1693) = true := Eq.refl true

private theorem scores1693 : scoresCheck 15 2 (witnessData witness1693) scaled1693.toList = true := Eq.refl true

private theorem margin1693 : marginCheck 15 (adjData adj1693) scaled1693.toList = true := Eq.refl true

private def vertices1693 : Vector code1693.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1693.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1693.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1693.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1693.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1693.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1693.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1693.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1693.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1693.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1693.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1693.extra 4))⟩]

private def edges1693 : List (code1693.Vertex × code1693.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1693.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1693.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1693.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1693.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1693.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1693.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1693.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1693.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1693.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1693.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1693.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1693.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1693.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1693.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1693.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1693.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1693.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1693.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1693.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1693.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1693.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1693.extra 4))⟩, Sum.inl 3)]

private theorem increasing1693 : MostafaCompact.increasing (vertices1693.toList.map (vertexKey code1693)) = true := Eq.refl true

private theorem verticesChecked1693 : (letI := codeOrder code1693; vertexVector code1693.Vertex) = vertices1693 :=
  vertexVector_of_increasing code1693 vertices1693 increasing1693

private theorem edgesChecked1693 : ((orderedEdges code1693) == edges1693) = true := Eq.refl true

private theorem adjRaw1693 : ((predecessorsFrom code1693 vertices1693 edges1693).toList == adj1693.toList) = true := Eq.refl true

private theorem adjChecked1693 : (letI := codeOrder code1693; indexedPredecessors code1693.graph) = adj1693 := by
  rw [← predecessorsFrom_eq, verticesChecked1693, beq_iff_eq.mp edgesChecked1693]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1693)

private theorem serial1693 : serialCode code1693 = [19, 288, 305, 563, 564] := Eq.refl [19, 288, 305, 563, 564]

private theorem decoded1693 : decodeKey 4 [19, 288, 305, 563, 564] = some code1693 := by
  rw [← serial1693]
  exact decodeKey_serial code1693 (by decide) (by decide +kernel)

private def code1694 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 0, 6].get⟩

private def adj1694 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 8, 14], [2, 3], [2, 8], [5, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1694 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 2), (5, 1), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 2), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1694 : Vector Nat 15 := #v[0, 26, 88, 48, 90, 54, 66, 10, 8, 41, 27, 14, 10, 19, 33]

private theorem bfs1694 : bfsCheck 15 (adjData adj1694) (witnessData witness1694) = true := Eq.refl true

private theorem scores1694 : scoresCheck 15 2 (witnessData witness1694) scaled1694.toList = true := Eq.refl true

private theorem margin1694 : marginCheck 15 (adjData adj1694) scaled1694.toList = true := Eq.refl true

private def vertices1694 : Vector code1694.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1694.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1694.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1694.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1694.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1694.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1694.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1694.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1694.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1694.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1694.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1694.extra 4))⟩]

private def edges1694 : List (code1694.Vertex × code1694.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1694.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1694.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1694.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1694.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1694.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1694.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1694.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1694.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1694.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1694.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1694.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1694.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1694.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1694.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1694.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1694.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1694.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1694.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1694.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1694.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1694.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1694.extra 4))⟩, Sum.inl 3)]

private theorem increasing1694 : MostafaCompact.increasing (vertices1694.toList.map (vertexKey code1694)) = true := Eq.refl true

private theorem verticesChecked1694 : (letI := codeOrder code1694; vertexVector code1694.Vertex) = vertices1694 :=
  vertexVector_of_increasing code1694 vertices1694 increasing1694

private theorem edgesChecked1694 : ((orderedEdges code1694) == edges1694) = true := Eq.refl true

private theorem adjRaw1694 : ((predecessorsFrom code1694 vertices1694 edges1694).toList == adj1694.toList) = true := Eq.refl true

private theorem adjChecked1694 : (letI := codeOrder code1694; indexedPredecessors code1694.graph) = adj1694 := by
  rw [← predecessorsFrom_eq, verticesChecked1694, beq_iff_eq.mp edgesChecked1694]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1694)

private theorem serial1694 : serialCode code1694 = [19, 288, 306, 560, 566] := Eq.refl [19, 288, 306, 560, 566]

private theorem decoded1694 : decodeKey 4 [19, 288, 306, 560, 566] = some code1694 := by
  rw [← serial1694]
  exact decodeKey_serial code1694 (by decide) (by decide +kernel)

private def code1695 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 1, 5].get⟩

private def adj1695 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 10], [8, 9, 14], [2, 3], [2, 8], [5, 7], [4, 5], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1695 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 1), (9, 3), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 2), (4, 1), (4, 1), (5, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (3, 1), (5, 1), (5, 2), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 3), (8, 3), (5, 3), (7, 3), (4, 2), (2, 1), (6, 3), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1695 : Vector Nat 15 := #v[0, 78, 272, 144, 225, 129, 198, 78, 64, 75, 110, 70, 39, 38, 70]

private theorem bfs1695 : bfsCheck 15 (adjData adj1695) (witnessData witness1695) = true := Eq.refl true

private theorem scores1695 : scoresCheck 15 6 (witnessData witness1695) scaled1695.toList = true := Eq.refl true

private theorem margin1695 : marginCheck 15 (adjData adj1695) scaled1695.toList = true := Eq.refl true

private def vertices1695 : Vector code1695.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1695.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1695.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1695.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1695.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1695.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1695.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1695.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1695.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1695.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1695.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1695.extra 4))⟩]

private def edges1695 : List (code1695.Vertex × code1695.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1695.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1695.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1695.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1695.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1695.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1695.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1695.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1695.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1695.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1695.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1695.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1695.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1695.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1695.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1695.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1695.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1695.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1695.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1695.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1695.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1695.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1695.extra 4))⟩, Sum.inl 3)]

private theorem increasing1695 : MostafaCompact.increasing (vertices1695.toList.map (vertexKey code1695)) = true := Eq.refl true

private theorem verticesChecked1695 : (letI := codeOrder code1695; vertexVector code1695.Vertex) = vertices1695 :=
  vertexVector_of_increasing code1695 vertices1695 increasing1695

private theorem edgesChecked1695 : ((orderedEdges code1695) == edges1695) = true := Eq.refl true

private theorem adjRaw1695 : ((predecessorsFrom code1695 vertices1695 edges1695).toList == adj1695.toList) = true := Eq.refl true

private theorem adjChecked1695 : (letI := codeOrder code1695; indexedPredecessors code1695.graph) = adj1695 := by
  rw [← predecessorsFrom_eq, verticesChecked1695, beq_iff_eq.mp edgesChecked1695]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1695)

private theorem serial1695 : serialCode code1695 = [19, 288, 306, 561, 565] := Eq.refl [19, 288, 306, 561, 565]

private theorem decoded1695 : decodeKey 4 [19, 288, 306, 561, 565] = some code1695 := by
  rw [← serial1695]
  exact decodeKey_serial code1695 (by decide) (by decide +kernel)

private def code1696 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 2, 4].get⟩

private def adj1696 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 11], [8, 10, 14], [2, 3], [2, 8], [5, 7], [4, 10], [5, 9], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1696 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (6, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (4, 2), (3, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 2), (1, 1), (5, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1696 : Vector Nat 15 := #v[0, 26, 92, 48, 67, 35, 66, 34, 28, 19, 11, 31, 19, 11, 15]

private theorem bfs1696 : bfsCheck 15 (adjData adj1696) (witnessData witness1696) = true := Eq.refl true

private theorem scores1696 : scoresCheck 15 2 (witnessData witness1696) scaled1696.toList = true := Eq.refl true

private theorem margin1696 : marginCheck 15 (adjData adj1696) scaled1696.toList = true := Eq.refl true

private def vertices1696 : Vector code1696.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1696.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1696.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1696.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1696.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1696.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1696.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1696.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1696.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1696.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1696.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1696.extra 4))⟩]

private def edges1696 : List (code1696.Vertex × code1696.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1696.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1696.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1696.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1696.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1696.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1696.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1696.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1696.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1696.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1696.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1696.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1696.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1696.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1696.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1696.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1696.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1696.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1696.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1696.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1696.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1696.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1696.extra 4))⟩, Sum.inl 3)]

private theorem increasing1696 : MostafaCompact.increasing (vertices1696.toList.map (vertexKey code1696)) = true := Eq.refl true

private theorem verticesChecked1696 : (letI := codeOrder code1696; vertexVector code1696.Vertex) = vertices1696 :=
  vertexVector_of_increasing code1696 vertices1696 increasing1696

private theorem edgesChecked1696 : ((orderedEdges code1696) == edges1696) = true := Eq.refl true

private theorem adjRaw1696 : ((predecessorsFrom code1696 vertices1696 edges1696).toList == adj1696.toList) = true := Eq.refl true

private theorem adjChecked1696 : (letI := codeOrder code1696; indexedPredecessors code1696.graph) = adj1696 := by
  rw [← predecessorsFrom_eq, verticesChecked1696, beq_iff_eq.mp edgesChecked1696]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1696)

private theorem serial1696 : serialCode code1696 = [19, 288, 306, 562, 564] := Eq.refl [19, 288, 306, 562, 564]

private theorem decoded1696 : decodeKey 4 [19, 288, 306, 562, 564] = some code1696 := by
  rw [← serial1696]
  exact decodeKey_serial code1696 (by decide) (by decide +kernel)

private def code1697 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 3, 3].get⟩

private def adj1697 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 12], [8, 11, 14], [2, 3], [2, 8], [5, 7], [4, 10], [9, 11], [5, 10], [4, 13], [12, 14], [5, 13]]

private def witness1697 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (6, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (5, 1), (6, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 3), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 3), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1697 : Vector Nat 15 := #v[0, 78, 278, 144, 201, 105, 198, 104, 86, 74, 44, 38, 74, 44, 38]

private theorem bfs1697 : bfsCheck 15 (adjData adj1697) (witnessData witness1697) = true := Eq.refl true

private theorem scores1697 : scoresCheck 15 6 (witnessData witness1697) scaled1697.toList = true := Eq.refl true

private theorem margin1697 : marginCheck 15 (adjData adj1697) scaled1697.toList = true := Eq.refl true

private def vertices1697 : Vector code1697.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1697.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1697.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1697.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1697.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1697.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1697.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1697.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1697.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1697.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1697.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1697.extra 4))⟩]

private def edges1697 : List (code1697.Vertex × code1697.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1697.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1697.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1697.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1697.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1697.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1697.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1697.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1697.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1697.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1697.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1697.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1697.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1697.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1697.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1697.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1697.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1697.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1697.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1697.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1697.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1697.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1697.extra 4))⟩, Sum.inl 3)]

private theorem increasing1697 : MostafaCompact.increasing (vertices1697.toList.map (vertexKey code1697)) = true := Eq.refl true

private theorem verticesChecked1697 : (letI := codeOrder code1697; vertexVector code1697.Vertex) = vertices1697 :=
  vertexVector_of_increasing code1697 vertices1697 increasing1697

private theorem edgesChecked1697 : ((orderedEdges code1697) == edges1697) = true := Eq.refl true

private theorem adjRaw1697 : ((predecessorsFrom code1697 vertices1697 edges1697).toList == adj1697.toList) = true := Eq.refl true

private theorem adjChecked1697 : (letI := codeOrder code1697; indexedPredecessors code1697.graph) = adj1697 := by
  rw [← predecessorsFrom_eq, verticesChecked1697, beq_iff_eq.mp edgesChecked1697]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1697)

private theorem serial1697 : serialCode code1697 = [19, 288, 306, 563, 563] := Eq.refl [19, 288, 306, 563, 563]

private theorem decoded1697 : decodeKey 4 [19, 288, 306, 563, 563] = some code1697 := by
  rw [← serial1697]
  exact decodeKey_serial code1697 (by decide) (by decide +kernel)

private def code1698 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 0, 5].get⟩

private def adj1698 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 10], [4, 9, 14], [2, 3], [2, 8], [7, 9], [5, 8], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1698 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (3, 1), (5, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1698 : Vector Nat 15 := #v[0, 26, 94, 48, 88, 56, 66, 18, 10, 14, 34, 18, 6, 10, 26]

private theorem bfs1698 : bfsCheck 15 (adjData adj1698) (witnessData witness1698) = true := Eq.refl true

private theorem scores1698 : scoresCheck 15 2 (witnessData witness1698) scaled1698.toList = true := Eq.refl true

private theorem margin1698 : marginCheck 15 (adjData adj1698) scaled1698.toList = true := Eq.refl true

private def vertices1698 : Vector code1698.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1698.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1698.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1698.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1698.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1698.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1698.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1698.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1698.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1698.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1698.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1698.extra 4))⟩]

private def edges1698 : List (code1698.Vertex × code1698.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1698.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1698.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1698.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1698.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1698.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1698.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1698.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1698.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1698.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1698.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1698.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1698.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1698.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1698.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1698.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1698.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1698.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1698.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1698.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1698.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1698.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1698.extra 4))⟩, Sum.inl 3)]

private theorem increasing1698 : MostafaCompact.increasing (vertices1698.toList.map (vertexKey code1698)) = true := Eq.refl true

private theorem verticesChecked1698 : (letI := codeOrder code1698; vertexVector code1698.Vertex) = vertices1698 :=
  vertexVector_of_increasing code1698 vertices1698 increasing1698

private theorem edgesChecked1698 : ((orderedEdges code1698) == edges1698) = true := Eq.refl true

private theorem adjRaw1698 : ((predecessorsFrom code1698 vertices1698 edges1698).toList == adj1698.toList) = true := Eq.refl true

private theorem adjChecked1698 : (letI := codeOrder code1698; indexedPredecessors code1698.graph) = adj1698 := by
  rw [← predecessorsFrom_eq, verticesChecked1698, beq_iff_eq.mp edgesChecked1698]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1698)

private theorem serial1698 : serialCode code1698 = [19, 288, 307, 560, 565] := Eq.refl [19, 288, 307, 560, 565]

private theorem decoded1698 : decodeKey 4 [19, 288, 307, 560, 565] = some code1698 := by
  rw [← serial1698]
  exact decodeKey_serial code1698 (by decide) (by decide +kernel)

private def code1699 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 1, 4].get⟩

private def adj1699 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 10, 11], [9, 10, 14], [2, 3], [2, 8], [7, 9], [5, 8], [4, 5], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1699 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (2, 1), (5, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1699 : Vector Nat 15 := #v[0, 26, 94, 48, 78, 38, 66, 25, 17, 14, 30, 30, 17, 9, 14]

private theorem bfs1699 : bfsCheck 15 (adjData adj1699) (witnessData witness1699) = true := Eq.refl true

private theorem scores1699 : scoresCheck 15 2 (witnessData witness1699) scaled1699.toList = true := Eq.refl true

private theorem margin1699 : marginCheck 15 (adjData adj1699) scaled1699.toList = true := Eq.refl true

private def vertices1699 : Vector code1699.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1699.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1699.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1699.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1699.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1699.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1699.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1699.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1699.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1699.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1699.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1699.extra 4))⟩]

private def edges1699 : List (code1699.Vertex × code1699.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1699.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1699.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1699.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1699.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1699.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1699.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1699.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1699.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1699.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1699.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1699.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1699.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1699.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1699.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1699.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1699.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1699.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1699.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1699.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1699.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1699.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1699.extra 4))⟩, Sum.inl 3)]

private theorem increasing1699 : MostafaCompact.increasing (vertices1699.toList.map (vertexKey code1699)) = true := Eq.refl true

private theorem verticesChecked1699 : (letI := codeOrder code1699; vertexVector code1699.Vertex) = vertices1699 :=
  vertexVector_of_increasing code1699 vertices1699 increasing1699

private theorem edgesChecked1699 : ((orderedEdges code1699) == edges1699) = true := Eq.refl true

private theorem adjRaw1699 : ((predecessorsFrom code1699 vertices1699 edges1699).toList == adj1699.toList) = true := Eq.refl true

private theorem adjChecked1699 : (letI := codeOrder code1699; indexedPredecessors code1699.graph) = adj1699 := by
  rw [← predecessorsFrom_eq, verticesChecked1699, beq_iff_eq.mp edgesChecked1699]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1699)

private theorem serial1699 : serialCode code1699 = [19, 288, 307, 561, 564] := Eq.refl [19, 288, 307, 561, 564]

private theorem decoded1699 : decodeKey 4 [19, 288, 307, 561, 564] = some code1699 := by
  rw [← serial1699]
  exact decodeKey_serial code1699 (by decide) (by decide +kernel)

private def code1700 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 2, 3].get⟩

private def adj1700 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 10, 12], [9, 11, 14], [2, 3], [2, 8], [7, 9], [5, 8], [4, 11], [5, 10], [4, 13], [12, 14], [5, 13]]

private def witness1700 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (8, 2), (3, 1), (5, 1), (6, 1), (7, 1), (6, 1), (7, 1), (6, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (7, 2), (2, 1), (4, 1), (5, 1), (6, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (6, 2), (1, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (0, 1), (5, 2), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (5, 2), (0, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1700 : Vector Nat 15 := #v[0, 26, 95, 48, 71, 27, 66, 31, 23, 19, 23, 15, 28, 18, 12]

private theorem bfs1700 : bfsCheck 15 (adjData adj1700) (witnessData witness1700) = true := Eq.refl true

private theorem scores1700 : scoresCheck 15 2 (witnessData witness1700) scaled1700.toList = true := Eq.refl true

private theorem margin1700 : marginCheck 15 (adjData adj1700) scaled1700.toList = true := Eq.refl true

private def vertices1700 : Vector code1700.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1700.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1700.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1700.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1700.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1700.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1700.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1700.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1700.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1700.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1700.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1700.extra 4))⟩]

private def edges1700 : List (code1700.Vertex × code1700.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1700.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1700.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1700.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1700.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1700.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1700.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1700.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1700.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1700.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1700.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1700.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1700.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1700.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1700.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1700.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1700.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1700.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1700.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1700.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1700.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1700.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1700.extra 4))⟩, Sum.inl 3)]

private theorem increasing1700 : MostafaCompact.increasing (vertices1700.toList.map (vertexKey code1700)) = true := Eq.refl true

private theorem verticesChecked1700 : (letI := codeOrder code1700; vertexVector code1700.Vertex) = vertices1700 :=
  vertexVector_of_increasing code1700 vertices1700 increasing1700

private theorem edgesChecked1700 : ((orderedEdges code1700) == edges1700) = true := Eq.refl true

private theorem adjRaw1700 : ((predecessorsFrom code1700 vertices1700 edges1700).toList == adj1700.toList) = true := Eq.refl true

private theorem adjChecked1700 : (letI := codeOrder code1700; indexedPredecessors code1700.graph) = adj1700 := by
  rw [← predecessorsFrom_eq, verticesChecked1700, beq_iff_eq.mp edgesChecked1700]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1700)

private theorem serial1700 : serialCode code1700 = [19, 288, 307, 562, 563] := Eq.refl [19, 288, 307, 562, 563]

private theorem decoded1700 : decodeKey 4 [19, 288, 307, 562, 563] = some code1700 := by
  rw [← serial1700]
  exact decodeKey_serial code1700 (by decide) (by decide +kernel)

private def code1701 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 4, 0, 4].get⟩

private def adj1701 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 11], [4, 10, 14], [2, 3], [2, 8], [7, 9], [8, 10], [5, 9], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1701 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 2), (4, 1), (4, 1), (5, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (2, 1), (5, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1701 : Vector Nat 15 := #v[0, 26, 98, 48, 84, 56, 66, 26, 14, 10, 18, 26, 10, 6, 18]

private theorem bfs1701 : bfsCheck 15 (adjData adj1701) (witnessData witness1701) = true := Eq.refl true

private theorem scores1701 : scoresCheck 15 2 (witnessData witness1701) scaled1701.toList = true := Eq.refl true

private theorem margin1701 : marginCheck 15 (adjData adj1701) scaled1701.toList = true := Eq.refl true

private def vertices1701 : Vector code1701.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1701.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1701.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1701.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1701.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1701.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1701.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1701.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1701.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1701.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1701.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1701.extra 4))⟩]

private def edges1701 : List (code1701.Vertex × code1701.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1701.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1701.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1701.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1701.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1701.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1701.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1701.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1701.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1701.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1701.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1701.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1701.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1701.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1701.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1701.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1701.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1701.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1701.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1701.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1701.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1701.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1701.extra 4))⟩, Sum.inl 3)]

private theorem increasing1701 : MostafaCompact.increasing (vertices1701.toList.map (vertexKey code1701)) = true := Eq.refl true

private theorem verticesChecked1701 : (letI := codeOrder code1701; vertexVector code1701.Vertex) = vertices1701 :=
  vertexVector_of_increasing code1701 vertices1701 increasing1701

private theorem edgesChecked1701 : ((orderedEdges code1701) == edges1701) = true := Eq.refl true

private theorem adjRaw1701 : ((predecessorsFrom code1701 vertices1701 edges1701).toList == adj1701.toList) = true := Eq.refl true

private theorem adjChecked1701 : (letI := codeOrder code1701; indexedPredecessors code1701.graph) = adj1701 := by
  rw [← predecessorsFrom_eq, verticesChecked1701, beq_iff_eq.mp edgesChecked1701]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1701)

private theorem serial1701 : serialCode code1701 = [19, 288, 308, 560, 564] := Eq.refl [19, 288, 308, 560, 564]

private theorem decoded1701 : decodeKey 4 [19, 288, 308, 560, 564] = some code1701 := by
  rw [← serial1701]
  exact decodeKey_serial code1701 (by decide) (by decide +kernel)

private def code1702 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 4, 1, 3].get⟩

private def adj1702 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 11, 12], [10, 11, 14], [2, 3], [2, 8], [7, 9], [8, 10], [5, 9], [4, 5], [4, 13], [12, 14], [5, 13]]

private def witness1702 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (6, 1), (6, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (5, 1), (5, 1), (6, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (0, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (1, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (1, 1), (5, 2), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1702 : Vector Nat 15 := #v[0, 78, 294, 144, 221, 113, 198, 98, 67, 50, 54, 91, 68, 34, 32]

private theorem bfs1702 : bfsCheck 15 (adjData adj1702) (witnessData witness1702) = true := Eq.refl true

private theorem scores1702 : scoresCheck 15 6 (witnessData witness1702) scaled1702.toList = true := Eq.refl true

private theorem margin1702 : marginCheck 15 (adjData adj1702) scaled1702.toList = true := Eq.refl true

private def vertices1702 : Vector code1702.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1702.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1702.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1702.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1702.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1702.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1702.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1702.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1702.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1702.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1702.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1702.extra 4))⟩]

private def edges1702 : List (code1702.Vertex × code1702.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1702.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1702.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1702.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1702.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1702.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1702.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1702.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1702.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1702.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1702.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1702.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1702.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1702.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1702.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1702.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1702.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1702.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1702.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1702.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1702.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1702.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1702.extra 4))⟩, Sum.inl 3)]

private theorem increasing1702 : MostafaCompact.increasing (vertices1702.toList.map (vertexKey code1702)) = true := Eq.refl true

private theorem verticesChecked1702 : (letI := codeOrder code1702; vertexVector code1702.Vertex) = vertices1702 :=
  vertexVector_of_increasing code1702 vertices1702 increasing1702

private theorem edgesChecked1702 : ((orderedEdges code1702) == edges1702) = true := Eq.refl true

private theorem adjRaw1702 : ((predecessorsFrom code1702 vertices1702 edges1702).toList == adj1702.toList) = true := Eq.refl true

private theorem adjChecked1702 : (letI := codeOrder code1702; indexedPredecessors code1702.graph) = adj1702 := by
  rw [← predecessorsFrom_eq, verticesChecked1702, beq_iff_eq.mp edgesChecked1702]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1702)

private theorem serial1702 : serialCode code1702 = [19, 288, 308, 561, 563] := Eq.refl [19, 288, 308, 561, 563]

private theorem decoded1702 : decodeKey 4 [19, 288, 308, 561, 563] = some code1702 := by
  rw [← serial1702]
  exact decodeKey_serial code1702 (by decide) (by decide +kernel)

private def code1703 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 4, 2, 2].get⟩

private def adj1703 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 11, 13], [10, 12, 14], [2, 3], [2, 8], [7, 9], [8, 10], [5, 9], [4, 12], [5, 11], [4, 14], [5, 13]]

private def witness1703 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (8, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (6, 1), (7, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (7, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (6, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 2), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (5, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 2), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1703 : Vector Nat 15 := #v[0, 26, 98, 48, 66, 26, 66, 38, 28, 22, 18, 22, 14, 22, 14]

private theorem bfs1703 : bfsCheck 15 (adjData adj1703) (witnessData witness1703) = true := Eq.refl true

private theorem scores1703 : scoresCheck 15 2 (witnessData witness1703) scaled1703.toList = true := Eq.refl true

private theorem margin1703 : marginCheck 15 (adjData adj1703) scaled1703.toList = true := Eq.refl true

private def vertices1703 : Vector code1703.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1703.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1703.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1703.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1703.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1703.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1703.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1703.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1703.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1703.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1703.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1703.extra 4))⟩]

private def edges1703 : List (code1703.Vertex × code1703.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1703.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1703.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1703.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1703.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1703.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1703.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1703.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1703.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1703.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1703.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1703.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1703.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1703.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1703.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1703.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1703.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1703.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1703.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1703.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1703.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1703.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1703.extra 4))⟩, Sum.inl 3)]

private theorem increasing1703 : MostafaCompact.increasing (vertices1703.toList.map (vertexKey code1703)) = true := Eq.refl true

private theorem verticesChecked1703 : (letI := codeOrder code1703; vertexVector code1703.Vertex) = vertices1703 :=
  vertexVector_of_increasing code1703 vertices1703 increasing1703

private theorem edgesChecked1703 : ((orderedEdges code1703) == edges1703) = true := Eq.refl true

private theorem adjRaw1703 : ((predecessorsFrom code1703 vertices1703 edges1703).toList == adj1703.toList) = true := Eq.refl true

private theorem adjChecked1703 : (letI := codeOrder code1703; indexedPredecessors code1703.graph) = adj1703 := by
  rw [← predecessorsFrom_eq, verticesChecked1703, beq_iff_eq.mp edgesChecked1703]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1703)

private theorem serial1703 : serialCode code1703 = [19, 288, 308, 562, 562] := Eq.refl [19, 288, 308, 562, 562]

private theorem decoded1703 : decodeKey 4 [19, 288, 308, 562, 562] = some code1703 := by
  rw [← serial1703]
  exact decodeKey_serial code1703 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1692).take 12 = [[19, 288, 305, 562, 565], [19, 288, 305, 563, 564], [19, 288, 306, 560, 566], [19, 288, 306, 561, 565], [19, 288, 306, 562, 564], [19, 288, 306, 563, 563], [19, 288, 307, 560, 565], [19, 288, 307, 561, 564], [19, 288, 307, 562, 563], [19, 288, 308, 560, 564], [19, 288, 308, 561, 563], [19, 288, 308, 562, 562]] :=
  Eq.refl [[19, 288, 305, 562, 565], [19, 288, 305, 563, 564], [19, 288, 306, 560, 566], [19, 288, 306, 561, 565], [19, 288, 306, 562, 564], [19, 288, 306, 563, 563], [19, 288, 307, 560, 565], [19, 288, 307, 561, 564], [19, 288, 307, 562, 563], [19, 288, 308, 560, 564], [19, 288, 308, 561, 563], [19, 288, 308, 562, 562]]

theorem slice1692 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1692 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1692 (MostafaFinal.strict_of_compact code1692 adj1692 witness1692
    scaled1692 2 adjChecked1692.symm bfs1692 scores1692 margin1692)
  (scoresOn_cons decoded1693 (MostafaFinal.strict_of_compact code1693 adj1693 witness1693
    scaled1693 2 adjChecked1693.symm bfs1693 scores1693 margin1693)
  (scoresOn_cons decoded1694 (MostafaFinal.strict_of_compact code1694 adj1694 witness1694
    scaled1694 2 adjChecked1694.symm bfs1694 scores1694 margin1694)
  (scoresOn_cons decoded1695 (MostafaFinal.strict_of_compact code1695 adj1695 witness1695
    scaled1695 6 adjChecked1695.symm bfs1695 scores1695 margin1695)
  (scoresOn_cons decoded1696 (MostafaFinal.strict_of_compact code1696 adj1696 witness1696
    scaled1696 2 adjChecked1696.symm bfs1696 scores1696 margin1696)
  (scoresOn_cons decoded1697 (MostafaFinal.strict_of_compact code1697 adj1697 witness1697
    scaled1697 6 adjChecked1697.symm bfs1697 scores1697 margin1697)
  (scoresOn_cons decoded1698 (MostafaFinal.strict_of_compact code1698 adj1698 witness1698
    scaled1698 2 adjChecked1698.symm bfs1698 scores1698 margin1698)
  (scoresOn_cons decoded1699 (MostafaFinal.strict_of_compact code1699 adj1699 witness1699
    scaled1699 2 adjChecked1699.symm bfs1699 scores1699 margin1699)
  (scoresOn_cons decoded1700 (MostafaFinal.strict_of_compact code1700 adj1700 witness1700
    scaled1700 2 adjChecked1700.symm bfs1700 scores1700 margin1700)
  (scoresOn_cons decoded1701 (MostafaFinal.strict_of_compact code1701 adj1701 witness1701
    scaled1701 2 adjChecked1701.symm bfs1701 scores1701 margin1701)
  (scoresOn_cons decoded1702 (MostafaFinal.strict_of_compact code1702 adj1702 witness1702
    scaled1702 6 adjChecked1702.symm bfs1702 scores1702 margin1702)
  (scoresOn_cons decoded1703 (MostafaFinal.strict_of_compact code1703 adj1703 witness1703
    scaled1703 2 adjChecked1703.symm bfs1703 scores1703 margin1703)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1692N12
