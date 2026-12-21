/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1740N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1740 through 1751. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1740N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1740 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 2, 1, 4].get⟩

private def adj1740 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 10, 11], [8, 10, 14], [3, 9], [2, 8], [5, 7], [2, 6], [4, 5], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1740 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 2), (3, 1), (6, 1), (7, 1), (4, 1), (7, 1), (7, 1), (8, 1), (9, 1), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 2), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (0, 1), (5, 2), (2, 1), (1, 1), (4, 2), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 2), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (2, 1), (6, 1), (4, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 1), (1, 1), (6, 2), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1740 : Vector Nat 15 := #v[0, 26, 99, 48, 73, 33, 66, 26, 19, 80, 20, 32, 18, 8, 12]

private theorem bfs1740 : bfsCheck 15 (adjData adj1740) (witnessData witness1740) = true := Eq.refl true

private theorem scores1740 : scoresCheck 15 2 (witnessData witness1740) scaled1740.toList = true := Eq.refl true

private theorem margin1740 : marginCheck 15 (adjData adj1740) scaled1740.toList = true := Eq.refl true

private def vertices1740 : Vector code1740.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1740.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1740.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1740.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1740.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1740.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1740.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1740.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1740.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1740.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1740.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1740.extra 4))⟩]

private def edges1740 : List (code1740.Vertex × code1740.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1740.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1740.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1740.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1740.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1740.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1740.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1740.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1740.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1740.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1740.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1740.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1740.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1740.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1740.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1740.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1740.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1740.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1740.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1740.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1740.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1740.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1740.extra 4))⟩, Sum.inl 3)]

private theorem increasing1740 : MostafaCompact.increasing (vertices1740.toList.map (vertexKey code1740)) = true := Eq.refl true

private theorem verticesChecked1740 : (letI := codeOrder code1740; vertexVector code1740.Vertex) = vertices1740 :=
  vertexVector_of_increasing code1740 vertices1740 increasing1740

private theorem edgesChecked1740 : ((orderedEdges code1740) == edges1740) = true := Eq.refl true

private theorem adjRaw1740 : ((predecessorsFrom code1740 vertices1740 edges1740).toList == adj1740.toList) = true := Eq.refl true

private theorem adjChecked1740 : (letI := codeOrder code1740; indexedPredecessors code1740.graph) = adj1740 := by
  rw [← predecessorsFrom_eq, verticesChecked1740, beq_iff_eq.mp edgesChecked1740]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1740)

private theorem serial1740 : serialCode code1740 = [20, 288, 306, 561, 564] := Eq.refl [20, 288, 306, 561, 564]

private theorem decoded1740 : decodeKey 4 [20, 288, 306, 561, 564] = some code1740 := by
  rw [← serial1740]
  exact decodeKey_serial code1740 (by decide) (by decide +kernel)

private def code1741 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 2, 2, 3].get⟩

private def adj1741 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 10, 12], [8, 11, 14], [3, 9], [2, 8], [5, 7], [2, 6], [4, 11], [5, 10], [4, 13], [12, 14], [5, 13]]

private def witness1741 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (4, 1), (7, 1), (8, 1), (7, 1), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (7, 1), (6, 1), (7, 1), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (2, 1), (5, 1), (4, 2), (3, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 1), (1, 1), (6, 2), (3, 1), (2, 1), (5, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1741 : Vector Nat 15 := #v[0, 26, 100, 48, 66, 26, 66, 33, 25, 80, 18, 8, 25, 13, 10]

private theorem bfs1741 : bfsCheck 15 (adjData adj1741) (witnessData witness1741) = true := Eq.refl true

private theorem scores1741 : scoresCheck 15 2 (witnessData witness1741) scaled1741.toList = true := Eq.refl true

private theorem margin1741 : marginCheck 15 (adjData adj1741) scaled1741.toList = true := Eq.refl true

private def vertices1741 : Vector code1741.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1741.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1741.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1741.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1741.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1741.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1741.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1741.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1741.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1741.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1741.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1741.extra 4))⟩]

private def edges1741 : List (code1741.Vertex × code1741.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1741.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1741.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1741.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1741.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1741.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1741.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1741.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1741.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1741.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1741.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1741.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1741.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1741.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1741.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1741.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1741.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1741.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1741.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1741.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1741.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1741.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1741.extra 4))⟩, Sum.inl 3)]

private theorem increasing1741 : MostafaCompact.increasing (vertices1741.toList.map (vertexKey code1741)) = true := Eq.refl true

private theorem verticesChecked1741 : (letI := codeOrder code1741; vertexVector code1741.Vertex) = vertices1741 :=
  vertexVector_of_increasing code1741 vertices1741 increasing1741

private theorem edgesChecked1741 : ((orderedEdges code1741) == edges1741) = true := Eq.refl true

private theorem adjRaw1741 : ((predecessorsFrom code1741 vertices1741 edges1741).toList == adj1741.toList) = true := Eq.refl true

private theorem adjChecked1741 : (letI := codeOrder code1741; indexedPredecessors code1741.graph) = adj1741 := by
  rw [← predecessorsFrom_eq, verticesChecked1741, beq_iff_eq.mp edgesChecked1741]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1741)

private theorem serial1741 : serialCode code1741 = [20, 288, 306, 562, 563] := Eq.refl [20, 288, 306, 562, 563]

private theorem decoded1741 : decodeKey 4 [20, 288, 306, 562, 563] = some code1741 := by
  rw [← serial1741]
  exact decodeKey_serial code1741 (by decide) (by decide +kernel)

private def code1742 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 3, 0, 4].get⟩

private def adj1742 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 11], [4, 9, 14], [3, 10], [2, 8], [7, 9], [5, 8], [2, 6], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1742 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (8, 2), (4, 1), (7, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (7, 2), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 2), (5, 1), (4, 1), (5, 3), (4, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 2), (2, 1), (6, 2), (5, 3), (4, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1742 : Vector Nat 15 := #v[0, 78, 306, 144, 251, 146, 198, 62, 32, 36, 240, 81, 32, 17, 51]

private theorem bfs1742 : bfsCheck 15 (adjData adj1742) (witnessData witness1742) = true := Eq.refl true

private theorem scores1742 : scoresCheck 15 6 (witnessData witness1742) scaled1742.toList = true := Eq.refl true

private theorem margin1742 : marginCheck 15 (adjData adj1742) scaled1742.toList = true := Eq.refl true

private def vertices1742 : Vector code1742.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1742.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1742.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1742.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1742.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1742.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1742.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1742.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1742.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1742.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1742.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1742.extra 4))⟩]

private def edges1742 : List (code1742.Vertex × code1742.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1742.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1742.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1742.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1742.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1742.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1742.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1742.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1742.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1742.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1742.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1742.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1742.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1742.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1742.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1742.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1742.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1742.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1742.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1742.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1742.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1742.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1742.extra 4))⟩, Sum.inl 3)]

private theorem increasing1742 : MostafaCompact.increasing (vertices1742.toList.map (vertexKey code1742)) = true := Eq.refl true

private theorem verticesChecked1742 : (letI := codeOrder code1742; vertexVector code1742.Vertex) = vertices1742 :=
  vertexVector_of_increasing code1742 vertices1742 increasing1742

private theorem edgesChecked1742 : ((orderedEdges code1742) == edges1742) = true := Eq.refl true

private theorem adjRaw1742 : ((predecessorsFrom code1742 vertices1742 edges1742).toList == adj1742.toList) = true := Eq.refl true

private theorem adjChecked1742 : (letI := codeOrder code1742; indexedPredecessors code1742.graph) = adj1742 := by
  rw [← predecessorsFrom_eq, verticesChecked1742, beq_iff_eq.mp edgesChecked1742]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1742)

private theorem serial1742 : serialCode code1742 = [20, 288, 307, 560, 564] := Eq.refl [20, 288, 307, 560, 564]

private theorem decoded1742 : decodeKey 4 [20, 288, 307, 560, 564] = some code1742 := by
  rw [← serial1742]
  exact decodeKey_serial code1742 (by decide) (by decide +kernel)

private def code1743 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 3, 1, 3].get⟩

private def adj1743 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 11, 12], [9, 11, 14], [3, 10], [2, 8], [7, 9], [5, 8], [2, 6], [4, 5], [4, 13], [12, 14], [5, 13]]

private def witness1743 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (7, 1), (7, 1), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (6, 1), (6, 1), (7, 1), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (5, 1), (5, 1), (6, 1), (7, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (4, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 2), (4, 1), (3, 1), (4, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (2, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 2), (1, 1), (6, 2), (4, 1), (3, 1), (2, 1), (5, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1743 : Vector Nat 15 := #v[0, 26, 102, 48, 73, 28, 66, 28, 18, 12, 80, 25, 24, 11, 9]

private theorem bfs1743 : bfsCheck 15 (adjData adj1743) (witnessData witness1743) = true := Eq.refl true

private theorem scores1743 : scoresCheck 15 2 (witnessData witness1743) scaled1743.toList = true := Eq.refl true

private theorem margin1743 : marginCheck 15 (adjData adj1743) scaled1743.toList = true := Eq.refl true

private def vertices1743 : Vector code1743.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1743.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1743.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1743.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1743.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1743.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1743.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1743.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1743.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1743.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1743.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1743.extra 4))⟩]

private def edges1743 : List (code1743.Vertex × code1743.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1743.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1743.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1743.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1743.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1743.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1743.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1743.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1743.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1743.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1743.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1743.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1743.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1743.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1743.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1743.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1743.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1743.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1743.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1743.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1743.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1743.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1743.extra 4))⟩, Sum.inl 3)]

private theorem increasing1743 : MostafaCompact.increasing (vertices1743.toList.map (vertexKey code1743)) = true := Eq.refl true

private theorem verticesChecked1743 : (letI := codeOrder code1743; vertexVector code1743.Vertex) = vertices1743 :=
  vertexVector_of_increasing code1743 vertices1743 increasing1743

private theorem edgesChecked1743 : ((orderedEdges code1743) == edges1743) = true := Eq.refl true

private theorem adjRaw1743 : ((predecessorsFrom code1743 vertices1743 edges1743).toList == adj1743.toList) = true := Eq.refl true

private theorem adjChecked1743 : (letI := codeOrder code1743; indexedPredecessors code1743.graph) = adj1743 := by
  rw [← predecessorsFrom_eq, verticesChecked1743, beq_iff_eq.mp edgesChecked1743]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1743)

private theorem serial1743 : serialCode code1743 = [20, 288, 307, 561, 563] := Eq.refl [20, 288, 307, 561, 563]

private theorem decoded1743 : decodeKey 4 [20, 288, 307, 561, 563] = some code1743 := by
  rw [← serial1743]
  exact decodeKey_serial code1743 (by decide) (by decide +kernel)

private def code1744 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 3, 2, 2].get⟩

private def adj1744 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 11, 13], [9, 12, 14], [3, 10], [2, 8], [7, 9], [5, 8], [2, 6], [4, 12], [5, 11], [4, 14], [5, 13]]

private def witness1744 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (9, 3), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (7, 1), (8, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (8, 3), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (6, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 3), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (7, 3), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 2), (3, 1), (2, 1), (3, 1), (4, 3), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(9, 3), (8, 3), (4, 3), (7, 3), (3, 2), (0, 1), (6, 3), (3, 1), (2, 1), (1, 1), (5, 3), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (6, 3), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 3), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (5, 3), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1744 : Vector Nat 15 := #v[0, 78, 308, 144, 204, 64, 198, 98, 68, 48, 240, 65, 35, 65, 35]

private theorem bfs1744 : bfsCheck 15 (adjData adj1744) (witnessData witness1744) = true := Eq.refl true

private theorem scores1744 : scoresCheck 15 6 (witnessData witness1744) scaled1744.toList = true := Eq.refl true

private theorem margin1744 : marginCheck 15 (adjData adj1744) scaled1744.toList = true := Eq.refl true

private def vertices1744 : Vector code1744.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1744.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1744.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1744.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1744.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1744.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1744.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1744.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1744.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1744.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1744.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1744.extra 4))⟩]

private def edges1744 : List (code1744.Vertex × code1744.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1744.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1744.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1744.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1744.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1744.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1744.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1744.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1744.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1744.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1744.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1744.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1744.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1744.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1744.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1744.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1744.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1744.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1744.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1744.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1744.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1744.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1744.extra 4))⟩, Sum.inl 3)]

private theorem increasing1744 : MostafaCompact.increasing (vertices1744.toList.map (vertexKey code1744)) = true := Eq.refl true

private theorem verticesChecked1744 : (letI := codeOrder code1744; vertexVector code1744.Vertex) = vertices1744 :=
  vertexVector_of_increasing code1744 vertices1744 increasing1744

private theorem edgesChecked1744 : ((orderedEdges code1744) == edges1744) = true := Eq.refl true

private theorem adjRaw1744 : ((predecessorsFrom code1744 vertices1744 edges1744).toList == adj1744.toList) = true := Eq.refl true

private theorem adjChecked1744 : (letI := codeOrder code1744; indexedPredecessors code1744.graph) = adj1744 := by
  rw [← predecessorsFrom_eq, verticesChecked1744, beq_iff_eq.mp edgesChecked1744]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1744)

private theorem serial1744 : serialCode code1744 = [20, 288, 307, 562, 562] := Eq.refl [20, 288, 307, 562, 562]

private theorem decoded1744 : decodeKey 4 [20, 288, 307, 562, 562] = some code1744 := by
  rw [← serial1744]
  exact decodeKey_serial code1744 (by decide) (by decide +kernel)

private def code1745 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 4, 0, 3].get⟩

private def adj1745 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 12], [4, 11, 14], [3, 10], [2, 8], [7, 9], [8, 11], [2, 6], [5, 9], [4, 13], [12, 14], [5, 13]]

private def witness1745 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (8, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (7, 1), (6, 1), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (2, 1), (5, 1), (4, 1), (5, 2), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1745 : Vector Nat 15 := #v[0, 26, 105, 48, 77, 47, 66, 29, 16, 9, 80, 15, 17, 2, 7]

private theorem bfs1745 : bfsCheck 15 (adjData adj1745) (witnessData witness1745) = true := Eq.refl true

private theorem scores1745 : scoresCheck 15 2 (witnessData witness1745) scaled1745.toList = true := Eq.refl true

private theorem margin1745 : marginCheck 15 (adjData adj1745) scaled1745.toList = true := Eq.refl true

private def vertices1745 : Vector code1745.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1745.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1745.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1745.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1745.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1745.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1745.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1745.extra 0))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1745.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1745.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1745.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1745.extra 4))⟩]

private def edges1745 : List (code1745.Vertex × code1745.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1745.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1745.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1745.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1745.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1745.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1745.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1745.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1745.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1745.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1745.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1745.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1745.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1745.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1745.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1745.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1745.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1745.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1745.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1745.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1745.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1745.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1745.extra 4))⟩, Sum.inl 3)]

private theorem increasing1745 : MostafaCompact.increasing (vertices1745.toList.map (vertexKey code1745)) = true := Eq.refl true

private theorem verticesChecked1745 : (letI := codeOrder code1745; vertexVector code1745.Vertex) = vertices1745 :=
  vertexVector_of_increasing code1745 vertices1745 increasing1745

private theorem edgesChecked1745 : ((orderedEdges code1745) == edges1745) = true := Eq.refl true

private theorem adjRaw1745 : ((predecessorsFrom code1745 vertices1745 edges1745).toList == adj1745.toList) = true := Eq.refl true

private theorem adjChecked1745 : (letI := codeOrder code1745; indexedPredecessors code1745.graph) = adj1745 := by
  rw [← predecessorsFrom_eq, verticesChecked1745, beq_iff_eq.mp edgesChecked1745]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1745)

private theorem serial1745 : serialCode code1745 = [20, 288, 308, 560, 563] := Eq.refl [20, 288, 308, 560, 563]

private theorem decoded1745 : decodeKey 4 [20, 288, 308, 560, 563] = some code1745 := by
  rw [← serial1745]
  exact decodeKey_serial code1745 (by decide) (by decide +kernel)

private def code1746 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 4, 1, 2].get⟩

private def adj1746 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 12, 13], [11, 12, 14], [3, 10], [2, 8], [7, 9], [8, 11], [2, 6], [5, 9], [4, 5], [4, 14], [5, 13]]

private def witness1746 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (9, 2), (7, 1), (7, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (8, 2), (6, 1), (6, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (7, 2), (5, 1), (5, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (0, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (6, 2), (4, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 2), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 1), (1, 1), (6, 2), (3, 1), (2, 1), (1, 1), (5, 2), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1746 : Vector Nat 15 := #v[0, 26, 105, 48, 66, 26, 66, 36, 24, 16, 80, 15, 24, 16, 6]

private theorem bfs1746 : bfsCheck 15 (adjData adj1746) (witnessData witness1746) = true := Eq.refl true

private theorem scores1746 : scoresCheck 15 2 (witnessData witness1746) scaled1746.toList = true := Eq.refl true

private theorem margin1746 : marginCheck 15 (adjData adj1746) scaled1746.toList = true := Eq.refl true

private def vertices1746 : Vector code1746.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1746.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1746.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1746.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1746.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1746.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1746.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1746.extra 0))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1746.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1746.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1746.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1746.extra 4))⟩]

private def edges1746 : List (code1746.Vertex × code1746.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1746.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1746.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1746.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1746.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1746.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1746.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1746.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1746.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1746.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1746.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1746.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1746.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1746.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1746.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1746.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1746.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1746.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1746.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1746.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1746.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1746.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1746.extra 4))⟩, Sum.inl 3)]

private theorem increasing1746 : MostafaCompact.increasing (vertices1746.toList.map (vertexKey code1746)) = true := Eq.refl true

private theorem verticesChecked1746 : (letI := codeOrder code1746; vertexVector code1746.Vertex) = vertices1746 :=
  vertexVector_of_increasing code1746 vertices1746 increasing1746

private theorem edgesChecked1746 : ((orderedEdges code1746) == edges1746) = true := Eq.refl true

private theorem adjRaw1746 : ((predecessorsFrom code1746 vertices1746 edges1746).toList == adj1746.toList) = true := Eq.refl true

private theorem adjChecked1746 : (letI := codeOrder code1746; indexedPredecessors code1746.graph) = adj1746 := by
  rw [← predecessorsFrom_eq, verticesChecked1746, beq_iff_eq.mp edgesChecked1746]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1746)

private theorem serial1746 : serialCode code1746 = [20, 288, 308, 561, 562] := Eq.refl [20, 288, 308, 561, 562]

private theorem decoded1746 : decodeKey 4 [20, 288, 308, 561, 562] = some code1746 := by
  rw [← serial1746]
  exact decodeKey_serial code1746 (by decide) (by decide +kernel)

private def code1747 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 5, 0, 2].get⟩

private def adj1747 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 13], [4, 12, 14], [3, 10], [2, 8], [7, 9], [8, 11], [2, 6], [9, 12], [5, 11], [4, 14], [5, 13]]

private def witness1747 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (9, 2), (8, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (8, 2), (7, 1), (6, 1), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (7, 2), (6, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (6, 2), (5, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 2), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 1), (2, 1), (6, 2), (3, 1), (2, 1), (1, 1), (5, 2), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 1), (4, 1), (5, 3), (3, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (1, 1), (5, 2), (4, 2), (5, 3), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1747 : Vector Nat 15 := #v[0, 78, 321, 144, 209, 134, 198, 114, 74, 44, 240, 39, 66, 26, 11]

private theorem bfs1747 : bfsCheck 15 (adjData adj1747) (witnessData witness1747) = true := Eq.refl true

private theorem scores1747 : scoresCheck 15 6 (witnessData witness1747) scaled1747.toList = true := Eq.refl true

private theorem margin1747 : marginCheck 15 (adjData adj1747) scaled1747.toList = true := Eq.refl true

private def vertices1747 : Vector code1747.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1747.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1747.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1747.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1747.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1747.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1747.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1747.extra 0))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1747.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1747.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1747.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1747.extra 4))⟩]

private def edges1747 : List (code1747.Vertex × code1747.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1747.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1747.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1747.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1747.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1747.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1747.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1747.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1747.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1747.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1747.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1747.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1747.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1747.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1747.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1747.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1747.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1747.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1747.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1747.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1747.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1747.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1747.extra 4))⟩, Sum.inl 3)]

private theorem increasing1747 : MostafaCompact.increasing (vertices1747.toList.map (vertexKey code1747)) = true := Eq.refl true

private theorem verticesChecked1747 : (letI := codeOrder code1747; vertexVector code1747.Vertex) = vertices1747 :=
  vertexVector_of_increasing code1747 vertices1747 increasing1747

private theorem edgesChecked1747 : ((orderedEdges code1747) == edges1747) = true := Eq.refl true

private theorem adjRaw1747 : ((predecessorsFrom code1747 vertices1747 edges1747).toList == adj1747.toList) = true := Eq.refl true

private theorem adjChecked1747 : (letI := codeOrder code1747; indexedPredecessors code1747.graph) = adj1747 := by
  rw [← predecessorsFrom_eq, verticesChecked1747, beq_iff_eq.mp edgesChecked1747]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1747)

private theorem serial1747 : serialCode code1747 = [20, 288, 309, 560, 562] := Eq.refl [20, 288, 309, 560, 562]

private theorem decoded1747 : decodeKey 4 [20, 288, 309, 560, 562] = some code1747 := by
  rw [← serial1747]
  exact decodeKey_serial code1747 (by decide) (by decide +kernel)

private def code1748 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 5, 1, 1].get⟩

private def adj1748 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 12, 14], [12, 13, 14], [3, 10], [2, 8], [7, 9], [8, 11], [2, 6], [9, 13], [4, 5], [5, 11], [4, 5]]

private def witness1748 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 2), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (9, 1), (7, 1), (9, 2), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 2), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (8, 1), (6, 1), (8, 2), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (4, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (7, 1), (5, 1), (7, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 2), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (0, 1), (5, 2), (4, 2), (4, 1), (3, 1), (4, 2), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 2), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (6, 1), (4, 1), (6, 2), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (5, 1), (3, 1), (5, 2), (3, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (4, 2), (2, 1), (6, 1), (3, 1), (2, 1), (1, 1), (5, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 2), (1, 1), (6, 2), (4, 1), (3, 1), (2, 1), (5, 2), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled1748 : Vector Nat 15 := #v[0, 26, 106, 48, 59, 29, 66, 44, 32, 22, 80, 14, 16, 16, 16]

private theorem bfs1748 : bfsCheck 15 (adjData adj1748) (witnessData witness1748) = true := Eq.refl true

private theorem scores1748 : scoresCheck 15 2 (witnessData witness1748) scaled1748.toList = true := Eq.refl true

private theorem margin1748 : marginCheck 15 (adjData adj1748) scaled1748.toList = true := Eq.refl true

private def vertices1748 : Vector code1748.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1748.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1748.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1748.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1748.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1748.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1748.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1748.extra 0))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1748.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1748.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1748.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1748.extra 4))⟩]

private def edges1748 : List (code1748.Vertex × code1748.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1748.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1748.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1748.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1748.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1748.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1748.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1748.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1748.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1748.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1748.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1748.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1748.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1748.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1748.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1748.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1748.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1748.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1748.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1748.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1748.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1748.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1748.extra 4))⟩, Sum.inl 3)]

private theorem increasing1748 : MostafaCompact.increasing (vertices1748.toList.map (vertexKey code1748)) = true := Eq.refl true

private theorem verticesChecked1748 : (letI := codeOrder code1748; vertexVector code1748.Vertex) = vertices1748 :=
  vertexVector_of_increasing code1748 vertices1748 increasing1748

private theorem edgesChecked1748 : ((orderedEdges code1748) == edges1748) = true := Eq.refl true

private theorem adjRaw1748 : ((predecessorsFrom code1748 vertices1748 edges1748).toList == adj1748.toList) = true := Eq.refl true

private theorem adjChecked1748 : (letI := codeOrder code1748; indexedPredecessors code1748.graph) = adj1748 := by
  rw [← predecessorsFrom_eq, verticesChecked1748, beq_iff_eq.mp edgesChecked1748]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1748)

private theorem serial1748 : serialCode code1748 = [20, 288, 309, 561, 561] := Eq.refl [20, 288, 309, 561, 561]

private theorem decoded1748 : decodeKey 4 [20, 288, 309, 561, 561] = some code1748 := by
  rw [← serial1748]
  exact decodeKey_serial code1748 (by decide) (by decide +kernel)

private def code1749 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 0, 5].get⟩

private def adj1749 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 6, 10], [2, 4], [4, 8, 14], [3, 9], [2, 6], [2, 7], [4, 11], [10, 12], [11, 13], [12, 14], [6, 13]]

private def witness1749 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (3, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (3, 1), (4, 1), (3, 1), (7, 2), (4, 1), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (4, 1), (2, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1749 : Vector Nat 15 := #v[0, 26, 92, 48, 52, 42, 52, 66, 42, 80, 30, 14, 6, 14, 30]

private theorem bfs1749 : bfsCheck 15 (adjData adj1749) (witnessData witness1749) = true := Eq.refl true

private theorem scores1749 : scoresCheck 15 2 (witnessData witness1749) scaled1749.toList = true := Eq.refl true

private theorem margin1749 : marginCheck 15 (adjData adj1749) scaled1749.toList = true := Eq.refl true

private def vertices1749 : Vector code1749.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1749.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1749.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1749.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1749.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1749.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1749.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1749.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1749.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1749.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1749.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1749.extra 4))⟩]

private def edges1749 : List (code1749.Vertex × code1749.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1749.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1749.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1749.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1749.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1749.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1749.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1749.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1749.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1749.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1749.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1749.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1749.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1749.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1749.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1749.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1749.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1749.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1749.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1749.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1749.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1749.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1749.extra 4))⟩, Sum.inl 3)]

private theorem increasing1749 : MostafaCompact.increasing (vertices1749.toList.map (vertexKey code1749)) = true := Eq.refl true

private theorem verticesChecked1749 : (letI := codeOrder code1749; vertexVector code1749.Vertex) = vertices1749 :=
  vertexVector_of_increasing code1749 vertices1749 increasing1749

private theorem edgesChecked1749 : ((orderedEdges code1749) == edges1749) = true := Eq.refl true

private theorem adjRaw1749 : ((predecessorsFrom code1749 vertices1749 edges1749).toList == adj1749.toList) = true := Eq.refl true

private theorem adjChecked1749 : (letI := codeOrder code1749; indexedPredecessors code1749.graph) = adj1749 := by
  rw [← predecessorsFrom_eq, verticesChecked1749, beq_iff_eq.mp edgesChecked1749]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1749)

private theorem serial1749 : serialCode code1749 = [20, 289, 305, 560, 565] := Eq.refl [20, 289, 305, 560, 565]

private theorem decoded1749 : decodeKey 4 [20, 289, 305, 560, 565] = some code1749 := by
  rw [← serial1749]
  exact decodeKey_serial code1749 (by decide) (by decide +kernel)

private def code1750 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 1, 4].get⟩

private def adj1750 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 10, 11], [2, 4], [8, 10, 14], [3, 9], [2, 6], [2, 7], [4, 6], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1750 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 2), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 2), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (4, 1), (2, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (4, 2), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1750 : Vector Nat 15 := #v[0, 26, 96, 48, 48, 44, 48, 66, 44, 80, 10, 22, 8, 8, 22]

private theorem bfs1750 : bfsCheck 15 (adjData adj1750) (witnessData witness1750) = true := Eq.refl true

private theorem scores1750 : scoresCheck 15 2 (witnessData witness1750) scaled1750.toList = true := Eq.refl true

private theorem margin1750 : marginCheck 15 (adjData adj1750) scaled1750.toList = true := Eq.refl true

private def vertices1750 : Vector code1750.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1750.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1750.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1750.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1750.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1750.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1750.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1750.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1750.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1750.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1750.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1750.extra 4))⟩]

private def edges1750 : List (code1750.Vertex × code1750.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1750.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1750.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1750.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1750.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1750.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1750.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1750.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1750.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1750.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1750.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1750.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1750.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1750.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1750.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1750.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1750.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1750.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1750.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1750.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1750.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1750.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1750.extra 4))⟩, Sum.inl 3)]

private theorem increasing1750 : MostafaCompact.increasing (vertices1750.toList.map (vertexKey code1750)) = true := Eq.refl true

private theorem verticesChecked1750 : (letI := codeOrder code1750; vertexVector code1750.Vertex) = vertices1750 :=
  vertexVector_of_increasing code1750 vertices1750 increasing1750

private theorem edgesChecked1750 : ((orderedEdges code1750) == edges1750) = true := Eq.refl true

private theorem adjRaw1750 : ((predecessorsFrom code1750 vertices1750 edges1750).toList == adj1750.toList) = true := Eq.refl true

private theorem adjChecked1750 : (letI := codeOrder code1750; indexedPredecessors code1750.graph) = adj1750 := by
  rw [← predecessorsFrom_eq, verticesChecked1750, beq_iff_eq.mp edgesChecked1750]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1750)

private theorem serial1750 : serialCode code1750 = [20, 289, 305, 561, 564] := Eq.refl [20, 289, 305, 561, 564]

private theorem decoded1750 : decodeKey 4 [20, 289, 305, 561, 564] = some code1750 := by
  rw [← serial1750]
  exact decodeKey_serial code1750 (by decide) (by decide +kernel)

private def code1751 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 2, 3].get⟩

private def adj1751 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 10, 12], [2, 4], [8, 11, 14], [3, 9], [2, 6], [2, 7], [4, 11], [6, 10], [4, 13], [12, 14], [6, 13]]

private def witness1751 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 1), (8, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 1), (7, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 1), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (2, 1), (6, 2), (3, 1), (5, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (4, 2), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1751 : Vector Nat 15 := #v[0, 26, 98, 48, 46, 45, 46, 66, 45, 80, 8, 8, 15, 8, 15]

private theorem bfs1751 : bfsCheck 15 (adjData adj1751) (witnessData witness1751) = true := Eq.refl true

private theorem scores1751 : scoresCheck 15 2 (witnessData witness1751) scaled1751.toList = true := Eq.refl true

private theorem margin1751 : marginCheck 15 (adjData adj1751) scaled1751.toList = true := Eq.refl true

private def vertices1751 : Vector code1751.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1751.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1751.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1751.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1751.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1751.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1751.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1751.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1751.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1751.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1751.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1751.extra 4))⟩]

private def edges1751 : List (code1751.Vertex × code1751.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1751.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1751.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1751.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1751.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1751.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1751.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1751.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1751.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1751.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1751.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1751.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1751.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1751.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1751.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1751.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1751.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1751.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1751.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1751.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1751.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1751.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1751.extra 4))⟩, Sum.inl 3)]

private theorem increasing1751 : MostafaCompact.increasing (vertices1751.toList.map (vertexKey code1751)) = true := Eq.refl true

private theorem verticesChecked1751 : (letI := codeOrder code1751; vertexVector code1751.Vertex) = vertices1751 :=
  vertexVector_of_increasing code1751 vertices1751 increasing1751

private theorem edgesChecked1751 : ((orderedEdges code1751) == edges1751) = true := Eq.refl true

private theorem adjRaw1751 : ((predecessorsFrom code1751 vertices1751 edges1751).toList == adj1751.toList) = true := Eq.refl true

private theorem adjChecked1751 : (letI := codeOrder code1751; indexedPredecessors code1751.graph) = adj1751 := by
  rw [← predecessorsFrom_eq, verticesChecked1751, beq_iff_eq.mp edgesChecked1751]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1751)

private theorem serial1751 : serialCode code1751 = [20, 289, 305, 562, 563] := Eq.refl [20, 289, 305, 562, 563]

private theorem decoded1751 : decodeKey 4 [20, 289, 305, 562, 563] = some code1751 := by
  rw [← serial1751]
  exact decodeKey_serial code1751 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1740).take 12 = [[20, 288, 306, 561, 564], [20, 288, 306, 562, 563], [20, 288, 307, 560, 564], [20, 288, 307, 561, 563], [20, 288, 307, 562, 562], [20, 288, 308, 560, 563], [20, 288, 308, 561, 562], [20, 288, 309, 560, 562], [20, 288, 309, 561, 561], [20, 289, 305, 560, 565], [20, 289, 305, 561, 564], [20, 289, 305, 562, 563]] :=
  Eq.refl [[20, 288, 306, 561, 564], [20, 288, 306, 562, 563], [20, 288, 307, 560, 564], [20, 288, 307, 561, 563], [20, 288, 307, 562, 562], [20, 288, 308, 560, 563], [20, 288, 308, 561, 562], [20, 288, 309, 560, 562], [20, 288, 309, 561, 561], [20, 289, 305, 560, 565], [20, 289, 305, 561, 564], [20, 289, 305, 562, 563]]

theorem slice1740 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1740 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1740 (MostafaFinal.strict_of_compact code1740 adj1740 witness1740
    scaled1740 2 adjChecked1740.symm bfs1740 scores1740 margin1740)
  (scoresOn_cons decoded1741 (MostafaFinal.strict_of_compact code1741 adj1741 witness1741
    scaled1741 2 adjChecked1741.symm bfs1741 scores1741 margin1741)
  (scoresOn_cons decoded1742 (MostafaFinal.strict_of_compact code1742 adj1742 witness1742
    scaled1742 6 adjChecked1742.symm bfs1742 scores1742 margin1742)
  (scoresOn_cons decoded1743 (MostafaFinal.strict_of_compact code1743 adj1743 witness1743
    scaled1743 2 adjChecked1743.symm bfs1743 scores1743 margin1743)
  (scoresOn_cons decoded1744 (MostafaFinal.strict_of_compact code1744 adj1744 witness1744
    scaled1744 6 adjChecked1744.symm bfs1744 scores1744 margin1744)
  (scoresOn_cons decoded1745 (MostafaFinal.strict_of_compact code1745 adj1745 witness1745
    scaled1745 2 adjChecked1745.symm bfs1745 scores1745 margin1745)
  (scoresOn_cons decoded1746 (MostafaFinal.strict_of_compact code1746 adj1746 witness1746
    scaled1746 2 adjChecked1746.symm bfs1746 scores1746 margin1746)
  (scoresOn_cons decoded1747 (MostafaFinal.strict_of_compact code1747 adj1747 witness1747
    scaled1747 6 adjChecked1747.symm bfs1747 scores1747 margin1747)
  (scoresOn_cons decoded1748 (MostafaFinal.strict_of_compact code1748 adj1748 witness1748
    scaled1748 2 adjChecked1748.symm bfs1748 scores1748 margin1748)
  (scoresOn_cons decoded1749 (MostafaFinal.strict_of_compact code1749 adj1749 witness1749
    scaled1749 2 adjChecked1749.symm bfs1749 scores1749 margin1749)
  (scoresOn_cons decoded1750 (MostafaFinal.strict_of_compact code1750 adj1750 witness1750
    scaled1750 2 adjChecked1750.symm bfs1750 scores1750 margin1750)
  (scoresOn_cons decoded1751 (MostafaFinal.strict_of_compact code1751 adj1751 witness1751
    scaled1751 2 adjChecked1751.symm bfs1751 scores1751 margin1751)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1740N12
