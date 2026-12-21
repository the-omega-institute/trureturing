/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1728N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1728 through 1739. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1728N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1728 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 4, 1, 1].get⟩

private def adj1728 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [7, 13, 14], [2, 7], [12, 13, 14], [4, 5], [2, 3], [2, 10], [9, 11], [10, 12], [6, 11], [4, 6], [4, 6]]

private def witness1728 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (9, 3), (6, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (8, 3), (5, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (7, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (5, 3), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (7, 3), (4, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (4, 1), (5, 3), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(9, 3), (8, 3), (5, 3), (7, 3), (2, 2), (4, 2), (0, 1), (3, 2), (6, 3), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (6, 3), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (5, 3), (3, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (4, 1), (2, 1), (5, 3), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 2), (5, 3), (1, 1), (4, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1728 : Vector Nat 15 := #v[0, 78, 288, 144, 139, 168, 75, 152, 198, 124, 104, 88, 72, 34, 34]

private theorem bfs1728 : bfsCheck 15 (adjData adj1728) (witnessData witness1728) = true := Eq.refl true

private theorem scores1728 : scoresCheck 15 6 (witnessData witness1728) scaled1728.toList = true := Eq.refl true

private theorem margin1728 : marginCheck 15 (adjData adj1728) scaled1728.toList = true := Eq.refl true

private def vertices1728 : Vector code1728.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1728.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1728.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1728.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1728.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1728.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1728.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1728.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1728.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1728.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1728.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1728.extra 4))⟩]

private def edges1728 : List (code1728.Vertex × code1728.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1728.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1728.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1728.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1728.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1728.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1728.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1728.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1728.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1728.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1728.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1728.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1728.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1728.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1728.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1728.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1728.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1728.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1728.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1728.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1728.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1728.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1728.extra 4))⟩, Sum.inl 3)]

private theorem increasing1728 : MostafaCompact.increasing (vertices1728.toList.map (vertexKey code1728)) = true := Eq.refl true

private theorem verticesChecked1728 : (letI := codeOrder code1728; vertexVector code1728.Vertex) = vertices1728 :=
  vertexVector_of_increasing code1728 vertices1728 increasing1728

private theorem edgesChecked1728 : ((orderedEdges code1728) == edges1728) = true := Eq.refl true

private theorem adjRaw1728 : ((predecessorsFrom code1728 vertices1728 edges1728).toList == adj1728.toList) = true := Eq.refl true

private theorem adjChecked1728 : (letI := codeOrder code1728; indexedPredecessors code1728.graph) = adj1728 := by
  rw [← predecessorsFrom_eq, verticesChecked1728, beq_iff_eq.mp edgesChecked1728]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1728)

private theorem serial1728 : serialCode code1728 = [19, 290, 308, 561, 561] := Eq.refl [19, 290, 308, 561, 561]

private theorem decoded1728 : decodeKey 4 [19, 290, 308, 561, 561] = some code1728 := by
  rw [← serial1728]
  exact decodeKey_serial code1728 (by decide) (by decide +kernel)

private def code1729 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 3, 3, 0, 2].get⟩

private def adj1729 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 10], [1, 8], [6, 9, 13], [2, 7], [4, 12, 14], [5, 9], [2, 3], [4, 7], [2, 11], [10, 12], [6, 11], [4, 14], [6, 13]]

private def witness1729 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (8, 1), (5, 1), (8, 1), (6, 1), (3, 1), (7, 1), (5, 1), (6, 1), (7, 1), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (7, 1), (4, 1), (7, 1), (5, 1), (2, 1), (6, 1), (4, 1), (5, 1), (6, 1), (8, 1), (8, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (6, 1), (3, 1), (6, 1), (4, 1), (1, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 1), (7, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (0, 1), (3, 1), (1, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (1, 1), (4, 1), (0, 1), (3, 1), (5, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (1, 1), (4, 1), (2, 2), (3, 1), (6, 1), (2, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (2, 2), (5, 2), (1, 1), (4, 2), (6, 1), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1729 : Vector Nat 15 := #v[0, 26, 92, 48, 38, 46, 38, 42, 66, 38, 46, 42, 38, 4, 4]

private theorem bfs1729 : bfsCheck 15 (adjData adj1729) (witnessData witness1729) = true := Eq.refl true

private theorem scores1729 : scoresCheck 15 2 (witnessData witness1729) scaled1729.toList = true := Eq.refl true

private theorem margin1729 : marginCheck 15 (adjData adj1729) scaled1729.toList = true := Eq.refl true

private def vertices1729 : Vector code1729.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1729.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1729.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1729.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1729.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1729.extra 0))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1729.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1729.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1729.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1729.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1729.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1729.extra 4))⟩]

private def edges1729 : List (code1729.Vertex × code1729.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1729.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1729.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1729.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1729.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1729.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1729.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1729.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1729.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1729.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1729.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1729.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1729.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1729.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1729.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1729.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1729.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1729.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1729.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1729.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1729.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1729.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1729.extra 4))⟩, Sum.inl 3)]

private theorem increasing1729 : MostafaCompact.increasing (vertices1729.toList.map (vertexKey code1729)) = true := Eq.refl true

private theorem verticesChecked1729 : (letI := codeOrder code1729; vertexVector code1729.Vertex) = vertices1729 :=
  vertexVector_of_increasing code1729 vertices1729 increasing1729

private theorem edgesChecked1729 : ((orderedEdges code1729) == edges1729) = true := Eq.refl true

private theorem adjRaw1729 : ((predecessorsFrom code1729 vertices1729 edges1729).toList == adj1729.toList) = true := Eq.refl true

private theorem adjChecked1729 : (letI := codeOrder code1729; indexedPredecessors code1729.graph) = adj1729 := by
  rw [← predecessorsFrom_eq, verticesChecked1729, beq_iff_eq.mp edgesChecked1729]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1729)

private theorem serial1729 : serialCode code1729 = [19, 291, 307, 560, 562] := Eq.refl [19, 291, 307, 560, 562]

private theorem decoded1729 : decodeKey 4 [19, 291, 307, 560, 562] = some code1729 := by
  rw [← serial1729]
  exact decodeKey_serial code1729 (by decide) (by decide +kernel)

private def code1730 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 3, 3, 1, 1].get⟩

private def adj1730 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 10], [1, 8], [9, 13, 14], [2, 7], [12, 13, 14], [5, 9], [2, 3], [4, 7], [2, 11], [10, 12], [6, 11], [4, 6], [4, 6]]

private def witness1730 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (8, 1), (5, 1), (8, 1), (6, 1), (3, 1), (7, 1), (5, 1), (6, 1), (7, 1), (9, 2), (9, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (7, 1), (4, 1), (7, 1), (5, 1), (2, 1), (6, 1), (4, 1), (5, 1), (6, 1), (8, 2), (8, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (6, 1), (3, 1), (6, 1), (4, 1), (1, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 2), (7, 2)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (0, 1), (3, 1), (2, 2), (2, 1), (5, 1), (1, 1), (5, 3), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (0, 1), (5, 3), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (2, 2), (5, 3), (0, 1), (4, 2), (5, 1), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (4, 2), (0, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (6, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (3, 2), (1, 1), (4, 1), (0, 1), (4, 1), (5, 3), (4, 2), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (5, 3), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (4, 1), (3, 1), (5, 3), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (4, 1), (1, 1), (5, 3), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (1, 1), (4, 1), (1, 1), (3, 1), (6, 2), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (1, 1), (4, 1), (1, 1), (3, 1), (6, 2), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1730 : Vector Nat 15 := #v[0, 78, 284, 144, 99, 144, 99, 128, 198, 112, 144, 128, 112, 26, 26]

private theorem bfs1730 : bfsCheck 15 (adjData adj1730) (witnessData witness1730) = true := Eq.refl true

private theorem scores1730 : scoresCheck 15 6 (witnessData witness1730) scaled1730.toList = true := Eq.refl true

private theorem margin1730 : marginCheck 15 (adjData adj1730) scaled1730.toList = true := Eq.refl true

private def vertices1730 : Vector code1730.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1730.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1730.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1730.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1730.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1730.extra 0))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1730.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1730.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1730.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1730.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1730.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1730.extra 4))⟩]

private def edges1730 : List (code1730.Vertex × code1730.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1730.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1730.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1730.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1730.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1730.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1730.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1730.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1730.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1730.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1730.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1730.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1730.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1730.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1730.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1730.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1730.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1730.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1730.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1730.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1730.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1730.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1730.extra 4))⟩, Sum.inl 3)]

private theorem increasing1730 : MostafaCompact.increasing (vertices1730.toList.map (vertexKey code1730)) = true := Eq.refl true

private theorem verticesChecked1730 : (letI := codeOrder code1730; vertexVector code1730.Vertex) = vertices1730 :=
  vertexVector_of_increasing code1730 vertices1730 increasing1730

private theorem edgesChecked1730 : ((orderedEdges code1730) == edges1730) = true := Eq.refl true

private theorem adjRaw1730 : ((predecessorsFrom code1730 vertices1730 edges1730).toList == adj1730.toList) = true := Eq.refl true

private theorem adjChecked1730 : (letI := codeOrder code1730; indexedPredecessors code1730.graph) = adj1730 := by
  rw [← predecessorsFrom_eq, verticesChecked1730, beq_iff_eq.mp edgesChecked1730]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1730)

private theorem serial1730 : serialCode code1730 = [19, 291, 307, 561, 561] := Eq.refl [19, 291, 307, 561, 561]

private theorem decoded1730 : decodeKey 4 [19, 291, 307, 561, 561] = some code1730 := by
  rw [← serial1730]
  exact decodeKey_serial code1730 (by decide) (by decide +kernel)

private def code1731 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 0, 7].get⟩

private def adj1731 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 5, 8], [2, 4, 14], [3, 7], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1731 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (4, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (4, 1), (4, 1), (7, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1731 : Vector Nat 15 := #v[0, 26, 90, 48, 54, 54, 66, 80, 42, 30, 18, 12, 18, 30, 42]

private theorem bfs1731 : bfsCheck 15 (adjData adj1731) (witnessData witness1731) = true := Eq.refl true

private theorem scores1731 : scoresCheck 15 2 (witnessData witness1731) scaled1731.toList = true := Eq.refl true

private theorem margin1731 : marginCheck 15 (adjData adj1731) scaled1731.toList = true := Eq.refl true

private def vertices1731 : Vector code1731.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1731.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1731.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1731.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1731.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1731.extra 4))⟩]

private def edges1731 : List (code1731.Vertex × code1731.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1731.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1731.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1731.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1731.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1731.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1731.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1731.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1731.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1731.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1731.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1731.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1731.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1731.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1731.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1731.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1731.extra 4))⟩, Sum.inl 3)]

private theorem increasing1731 : MostafaCompact.increasing (vertices1731.toList.map (vertexKey code1731)) = true := Eq.refl true

private theorem verticesChecked1731 : (letI := codeOrder code1731; vertexVector code1731.Vertex) = vertices1731 :=
  vertexVector_of_increasing code1731 vertices1731 increasing1731

private theorem edgesChecked1731 : ((orderedEdges code1731) == edges1731) = true := Eq.refl true

private theorem adjRaw1731 : ((predecessorsFrom code1731 vertices1731 edges1731).toList == adj1731.toList) = true := Eq.refl true

private theorem adjChecked1731 : (letI := codeOrder code1731; indexedPredecessors code1731.graph) = adj1731 := by
  rw [← predecessorsFrom_eq, verticesChecked1731, beq_iff_eq.mp edgesChecked1731]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1731)

private theorem serial1731 : serialCode code1731 = [20, 288, 304, 560, 567] := Eq.refl [20, 288, 304, 560, 567]

private theorem decoded1731 : decodeKey 4 [20, 288, 304, 560, 567] = some code1731 := by
  rw [← serial1731]
  exact decodeKey_serial code1731 (by decide) (by decide +kernel)

private def code1732 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 1, 6].get⟩

private def adj1732 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 9], [2, 8, 14], [3, 7], [2, 6], [4, 5], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1732 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 2), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (1, 1), (4, 2), (3, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (4, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 2), (2, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1732 : Vector Nat 15 := #v[0, 26, 96, 48, 54, 54, 66, 80, 6, 36, 24, 12, 12, 24, 36]

private theorem bfs1732 : bfsCheck 15 (adjData adj1732) (witnessData witness1732) = true := Eq.refl true

private theorem scores1732 : scoresCheck 15 2 (witnessData witness1732) scaled1732.toList = true := Eq.refl true

private theorem margin1732 : marginCheck 15 (adjData adj1732) scaled1732.toList = true := Eq.refl true

private def vertices1732 : Vector code1732.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1732.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1732.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1732.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1732.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1732.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1732.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1732.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1732.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1732.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1732.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1732.extra 4))⟩]

private def edges1732 : List (code1732.Vertex × code1732.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1732.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1732.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1732.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1732.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1732.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1732.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1732.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1732.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1732.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1732.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1732.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1732.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1732.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1732.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1732.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1732.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1732.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1732.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1732.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1732.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1732.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1732.extra 4))⟩, Sum.inl 3)]

private theorem increasing1732 : MostafaCompact.increasing (vertices1732.toList.map (vertexKey code1732)) = true := Eq.refl true

private theorem verticesChecked1732 : (letI := codeOrder code1732; vertexVector code1732.Vertex) = vertices1732 :=
  vertexVector_of_increasing code1732 vertices1732 increasing1732

private theorem edgesChecked1732 : ((orderedEdges code1732) == edges1732) = true := Eq.refl true

private theorem adjRaw1732 : ((predecessorsFrom code1732 vertices1732 edges1732).toList == adj1732.toList) = true := Eq.refl true

private theorem adjChecked1732 : (letI := codeOrder code1732; indexedPredecessors code1732.graph) = adj1732 := by
  rw [← predecessorsFrom_eq, verticesChecked1732, beq_iff_eq.mp edgesChecked1732]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1732)

private theorem serial1732 : serialCode code1732 = [20, 288, 304, 561, 566] := Eq.refl [20, 288, 304, 561, 566]

private theorem decoded1732 : decodeKey 4 [20, 288, 304, 561, 566] = some code1732 := by
  rw [← serial1732]
  exact decodeKey_serial code1732 (by decide) (by decide +kernel)

private def code1733 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 2, 5].get⟩

private def adj1733 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 10], [2, 9, 14], [3, 7], [2, 6], [4, 9], [5, 8], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1733 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (7, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (4, 2), (5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 1), (3, 1), (6, 2), (5, 2), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 2), (2, 1), (5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1733 : Vector Nat 15 := #v[0, 26, 99, 48, 56, 56, 66, 80, 6, 6, 30, 16, 9, 16, 30]

private theorem bfs1733 : bfsCheck 15 (adjData adj1733) (witnessData witness1733) = true := Eq.refl true

private theorem scores1733 : scoresCheck 15 2 (witnessData witness1733) scaled1733.toList = true := Eq.refl true

private theorem margin1733 : marginCheck 15 (adjData adj1733) scaled1733.toList = true := Eq.refl true

private def vertices1733 : Vector code1733.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1733.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1733.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1733.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1733.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1733.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1733.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1733.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1733.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1733.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1733.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1733.extra 4))⟩]

private def edges1733 : List (code1733.Vertex × code1733.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1733.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1733.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1733.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1733.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1733.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1733.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1733.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1733.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1733.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1733.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1733.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1733.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1733.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1733.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1733.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1733.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1733.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1733.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1733.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1733.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1733.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1733.extra 4))⟩, Sum.inl 3)]

private theorem increasing1733 : MostafaCompact.increasing (vertices1733.toList.map (vertexKey code1733)) = true := Eq.refl true

private theorem verticesChecked1733 : (letI := codeOrder code1733; vertexVector code1733.Vertex) = vertices1733 :=
  vertexVector_of_increasing code1733 vertices1733 increasing1733

private theorem edgesChecked1733 : ((orderedEdges code1733) == edges1733) = true := Eq.refl true

private theorem adjRaw1733 : ((predecessorsFrom code1733 vertices1733 edges1733).toList == adj1733.toList) = true := Eq.refl true

private theorem adjChecked1733 : (letI := codeOrder code1733; indexedPredecessors code1733.graph) = adj1733 := by
  rw [← predecessorsFrom_eq, verticesChecked1733, beq_iff_eq.mp edgesChecked1733]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1733)

private theorem serial1733 : serialCode code1733 = [20, 288, 304, 562, 565] := Eq.refl [20, 288, 304, 562, 565]

private theorem decoded1733 : decodeKey 4 [20, 288, 304, 562, 565] = some code1733 := by
  rw [← serial1733]
  exact decodeKey_serial code1733 (by decide) (by decide +kernel)

private def code1734 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 3, 4].get⟩

private def adj1734 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 11], [2, 10, 14], [3, 7], [2, 6], [4, 9], [8, 10], [5, 9], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1734 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (2, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (2, 1), (5, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1734 : Vector Nat 15 := #v[0, 26, 100, 48, 58, 58, 66, 80, 14, 6, 14, 22, 8, 8, 22]

private theorem bfs1734 : bfsCheck 15 (adjData adj1734) (witnessData witness1734) = true := Eq.refl true

private theorem scores1734 : scoresCheck 15 2 (witnessData witness1734) scaled1734.toList = true := Eq.refl true

private theorem margin1734 : marginCheck 15 (adjData adj1734) scaled1734.toList = true := Eq.refl true

private def vertices1734 : Vector code1734.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1734.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1734.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1734.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1734.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1734.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1734.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1734.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1734.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1734.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1734.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1734.extra 4))⟩]

private def edges1734 : List (code1734.Vertex × code1734.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1734.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1734.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1734.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1734.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1734.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1734.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1734.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1734.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1734.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1734.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1734.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1734.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1734.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1734.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1734.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1734.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1734.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1734.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1734.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1734.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1734.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1734.extra 4))⟩, Sum.inl 3)]

private theorem increasing1734 : MostafaCompact.increasing (vertices1734.toList.map (vertexKey code1734)) = true := Eq.refl true

private theorem verticesChecked1734 : (letI := codeOrder code1734; vertexVector code1734.Vertex) = vertices1734 :=
  vertexVector_of_increasing code1734 vertices1734 increasing1734

private theorem edgesChecked1734 : ((orderedEdges code1734) == edges1734) = true := Eq.refl true

private theorem adjRaw1734 : ((predecessorsFrom code1734 vertices1734 edges1734).toList == adj1734.toList) = true := Eq.refl true

private theorem adjChecked1734 : (letI := codeOrder code1734; indexedPredecessors code1734.graph) = adj1734 := by
  rw [← predecessorsFrom_eq, verticesChecked1734, beq_iff_eq.mp edgesChecked1734]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1734)

private theorem serial1734 : serialCode code1734 = [20, 288, 304, 563, 564] := Eq.refl [20, 288, 304, 563, 564]

private theorem decoded1734 : decodeKey 4 [20, 288, 304, 563, 564] = some code1734 := by
  rw [← serial1734]
  exact decodeKey_serial code1734 (by decide) (by decide +kernel)

private def code1735 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 0, 6].get⟩

private def adj1735 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 5, 9], [4, 7, 14], [3, 8], [2, 5], [2, 6], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1735 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (3, 1), (6, 1), (4, 1), (7, 1), (8, 1), (9, 1), (10, 3), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (2, 1), (5, 1), (3, 1), (6, 1), (7, 1), (8, 1), (9, 3), (8, 2), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (4, 2), (1, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (4, 2), (6, 1), (5, 3), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 3), (9, 3), (5, 3), (8, 3), (4, 2), (3, 1), (7, 3), (4, 1), (6, 3), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 1), (2, 1), (6, 2), (3, 1), (5, 2), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1735 : Vector Nat 15 := #v[0, 78, 281, 144, 229, 154, 198, 66, 240, 121, 79, 39, 29, 59, 101]

private theorem bfs1735 : bfsCheck 15 (adjData adj1735) (witnessData witness1735) = true := Eq.refl true

private theorem scores1735 : scoresCheck 15 6 (witnessData witness1735) scaled1735.toList = true := Eq.refl true

private theorem margin1735 : marginCheck 15 (adjData adj1735) scaled1735.toList = true := Eq.refl true

private def vertices1735 : Vector code1735.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1735.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1735.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1735.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1735.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1735.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1735.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1735.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1735.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1735.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1735.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1735.extra 4))⟩]

private def edges1735 : List (code1735.Vertex × code1735.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1735.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1735.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1735.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1735.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1735.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1735.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1735.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1735.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1735.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1735.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1735.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1735.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1735.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1735.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1735.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1735.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1735.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1735.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1735.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1735.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1735.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1735.extra 4))⟩, Sum.inl 3)]

private theorem increasing1735 : MostafaCompact.increasing (vertices1735.toList.map (vertexKey code1735)) = true := Eq.refl true

private theorem verticesChecked1735 : (letI := codeOrder code1735; vertexVector code1735.Vertex) = vertices1735 :=
  vertexVector_of_increasing code1735 vertices1735 increasing1735

private theorem edgesChecked1735 : ((orderedEdges code1735) == edges1735) = true := Eq.refl true

private theorem adjRaw1735 : ((predecessorsFrom code1735 vertices1735 edges1735).toList == adj1735.toList) = true := Eq.refl true

private theorem adjChecked1735 : (letI := codeOrder code1735; indexedPredecessors code1735.graph) = adj1735 := by
  rw [← predecessorsFrom_eq, verticesChecked1735, beq_iff_eq.mp edgesChecked1735]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1735)

private theorem serial1735 : serialCode code1735 = [20, 288, 305, 560, 566] := Eq.refl [20, 288, 305, 560, 566]

private theorem decoded1735 : decodeKey 4 [20, 288, 305, 560, 566] = some code1735 := by
  rw [← serial1735]
  exact decodeKey_serial code1735 (by decide) (by decide +kernel)

private def code1736 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 1, 5].get⟩

private def adj1736 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 9, 10], [7, 9, 14], [3, 8], [2, 5], [2, 6], [4, 5], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1736 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (7, 1), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (4, 2), (5, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (3, 1), (6, 1), (4, 1), (5, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (4, 2), (2, 1), (6, 1), (3, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1736 : Vector Nat 15 := #v[0, 26, 96, 48, 61, 41, 66, 36, 80, 9, 35, 21, 9, 11, 25]

private theorem bfs1736 : bfsCheck 15 (adjData adj1736) (witnessData witness1736) = true := Eq.refl true

private theorem scores1736 : scoresCheck 15 2 (witnessData witness1736) scaled1736.toList = true := Eq.refl true

private theorem margin1736 : marginCheck 15 (adjData adj1736) scaled1736.toList = true := Eq.refl true

private def vertices1736 : Vector code1736.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1736.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1736.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1736.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1736.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1736.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1736.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1736.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1736.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1736.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1736.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1736.extra 4))⟩]

private def edges1736 : List (code1736.Vertex × code1736.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1736.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1736.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1736.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1736.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1736.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1736.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1736.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1736.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1736.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1736.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1736.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1736.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1736.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1736.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1736.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1736.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1736.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1736.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1736.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1736.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1736.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1736.extra 4))⟩, Sum.inl 3)]

private theorem increasing1736 : MostafaCompact.increasing (vertices1736.toList.map (vertexKey code1736)) = true := Eq.refl true

private theorem verticesChecked1736 : (letI := codeOrder code1736; vertexVector code1736.Vertex) = vertices1736 :=
  vertexVector_of_increasing code1736 vertices1736 increasing1736

private theorem edgesChecked1736 : ((orderedEdges code1736) == edges1736) = true := Eq.refl true

private theorem adjRaw1736 : ((predecessorsFrom code1736 vertices1736 edges1736).toList == adj1736.toList) = true := Eq.refl true

private theorem adjChecked1736 : (letI := codeOrder code1736; indexedPredecessors code1736.graph) = adj1736 := by
  rw [← predecessorsFrom_eq, verticesChecked1736, beq_iff_eq.mp edgesChecked1736]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1736)

private theorem serial1736 : serialCode code1736 = [20, 288, 305, 561, 565] := Eq.refl [20, 288, 305, 561, 565]

private theorem decoded1736 : decodeKey 4 [20, 288, 305, 561, 565] = some code1736 := by
  rw [← serial1736]
  exact decodeKey_serial code1736 (by decide) (by decide +kernel)

private def code1737 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 2, 4].get⟩

private def adj1737 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 9, 11], [7, 10, 14], [3, 8], [2, 5], [2, 6], [4, 10], [5, 9], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1737 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (7, 1), (8, 2), (7, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (0, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 3), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 2), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (3, 1), (2, 1), (6, 2), (3, 1), (5, 2), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 3), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1737 : Vector Nat 15 := #v[0, 78, 295, 144, 184, 124, 198, 115, 240, 40, 25, 83, 43, 28, 53]

private theorem bfs1737 : bfsCheck 15 (adjData adj1737) (witnessData witness1737) = true := Eq.refl true

private theorem scores1737 : scoresCheck 15 6 (witnessData witness1737) scaled1737.toList = true := Eq.refl true

private theorem margin1737 : marginCheck 15 (adjData adj1737) scaled1737.toList = true := Eq.refl true

private def vertices1737 : Vector code1737.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1737.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1737.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1737.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1737.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1737.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1737.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1737.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1737.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1737.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1737.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1737.extra 4))⟩]

private def edges1737 : List (code1737.Vertex × code1737.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1737.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1737.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1737.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1737.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1737.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1737.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1737.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1737.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1737.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1737.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1737.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1737.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1737.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1737.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1737.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1737.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1737.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1737.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1737.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1737.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1737.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1737.extra 4))⟩, Sum.inl 3)]

private theorem increasing1737 : MostafaCompact.increasing (vertices1737.toList.map (vertexKey code1737)) = true := Eq.refl true

private theorem verticesChecked1737 : (letI := codeOrder code1737; vertexVector code1737.Vertex) = vertices1737 :=
  vertexVector_of_increasing code1737 vertices1737 increasing1737

private theorem edgesChecked1737 : ((orderedEdges code1737) == edges1737) = true := Eq.refl true

private theorem adjRaw1737 : ((predecessorsFrom code1737 vertices1737 edges1737).toList == adj1737.toList) = true := Eq.refl true

private theorem adjChecked1737 : (letI := codeOrder code1737; indexedPredecessors code1737.graph) = adj1737 := by
  rw [← predecessorsFrom_eq, verticesChecked1737, beq_iff_eq.mp edgesChecked1737]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1737)

private theorem serial1737 : serialCode code1737 = [20, 288, 305, 562, 564] := Eq.refl [20, 288, 305, 562, 564]

private theorem decoded1737 : decodeKey 4 [20, 288, 305, 562, 564] = some code1737 := by
  rw [← serial1737]
  exact decodeKey_serial code1737 (by decide) (by decide +kernel)

private def code1738 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 3, 3].get⟩

private def adj1738 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 9, 12], [7, 11, 14], [3, 8], [2, 5], [2, 6], [4, 10], [9, 11], [5, 10], [4, 13], [12, 14], [5, 13]]

private def witness1738 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (7, 1), (8, 1), (8, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (2, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (1, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1738 : Vector Nat 15 := #v[0, 26, 98, 48, 61, 41, 66, 38, 80, 20, 8, 10, 20, 8, 10]

private theorem bfs1738 : bfsCheck 15 (adjData adj1738) (witnessData witness1738) = true := Eq.refl true

private theorem scores1738 : scoresCheck 15 2 (witnessData witness1738) scaled1738.toList = true := Eq.refl true

private theorem margin1738 : marginCheck 15 (adjData adj1738) scaled1738.toList = true := Eq.refl true

private def vertices1738 : Vector code1738.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1738.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1738.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1738.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1738.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1738.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1738.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1738.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1738.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1738.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1738.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1738.extra 4))⟩]

private def edges1738 : List (code1738.Vertex × code1738.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1738.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1738.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1738.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1738.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1738.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1738.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1738.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1738.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1738.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1738.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1738.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1738.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1738.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1738.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1738.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1738.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1738.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1738.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1738.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1738.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1738.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1738.extra 4))⟩, Sum.inl 3)]

private theorem increasing1738 : MostafaCompact.increasing (vertices1738.toList.map (vertexKey code1738)) = true := Eq.refl true

private theorem verticesChecked1738 : (letI := codeOrder code1738; vertexVector code1738.Vertex) = vertices1738 :=
  vertexVector_of_increasing code1738 vertices1738 increasing1738

private theorem edgesChecked1738 : ((orderedEdges code1738) == edges1738) = true := Eq.refl true

private theorem adjRaw1738 : ((predecessorsFrom code1738 vertices1738 edges1738).toList == adj1738.toList) = true := Eq.refl true

private theorem adjChecked1738 : (letI := codeOrder code1738; indexedPredecessors code1738.graph) = adj1738 := by
  rw [← predecessorsFrom_eq, verticesChecked1738, beq_iff_eq.mp edgesChecked1738]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1738)

private theorem serial1738 : serialCode code1738 = [20, 288, 305, 563, 563] := Eq.refl [20, 288, 305, 563, 563]

private theorem decoded1738 : decodeKey 4 [20, 288, 305, 563, 563] = some code1738 := by
  rw [← serial1738]
  exact decodeKey_serial code1738 (by decide) (by decide +kernel)

private def code1739 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 2, 0, 5].get⟩

private def adj1739 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 8, 14], [3, 9], [2, 8], [5, 7], [2, 6], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1739 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (4, 1), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (3, 1), (6, 1), (5, 2), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 1), (2, 1), (6, 1), (4, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1739 : Vector Nat 15 := #v[0, 26, 97, 48, 87, 47, 66, 12, 7, 80, 35, 19, 6, 9, 25]

private theorem bfs1739 : bfsCheck 15 (adjData adj1739) (witnessData witness1739) = true := Eq.refl true

private theorem scores1739 : scoresCheck 15 2 (witnessData witness1739) scaled1739.toList = true := Eq.refl true

private theorem margin1739 : marginCheck 15 (adjData adj1739) scaled1739.toList = true := Eq.refl true

private def vertices1739 : Vector code1739.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1739.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1739.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1739.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1739.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1739.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1739.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1739.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1739.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1739.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1739.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1739.extra 4))⟩]

private def edges1739 : List (code1739.Vertex × code1739.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1739.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1739.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1739.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1739.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1739.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1739.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1739.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1739.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1739.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1739.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1739.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1739.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1739.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1739.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1739.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1739.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1739.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1739.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1739.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1739.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1739.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1739.extra 4))⟩, Sum.inl 3)]

private theorem increasing1739 : MostafaCompact.increasing (vertices1739.toList.map (vertexKey code1739)) = true := Eq.refl true

private theorem verticesChecked1739 : (letI := codeOrder code1739; vertexVector code1739.Vertex) = vertices1739 :=
  vertexVector_of_increasing code1739 vertices1739 increasing1739

private theorem edgesChecked1739 : ((orderedEdges code1739) == edges1739) = true := Eq.refl true

private theorem adjRaw1739 : ((predecessorsFrom code1739 vertices1739 edges1739).toList == adj1739.toList) = true := Eq.refl true

private theorem adjChecked1739 : (letI := codeOrder code1739; indexedPredecessors code1739.graph) = adj1739 := by
  rw [← predecessorsFrom_eq, verticesChecked1739, beq_iff_eq.mp edgesChecked1739]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1739)

private theorem serial1739 : serialCode code1739 = [20, 288, 306, 560, 565] := Eq.refl [20, 288, 306, 560, 565]

private theorem decoded1739 : decodeKey 4 [20, 288, 306, 560, 565] = some code1739 := by
  rw [← serial1739]
  exact decodeKey_serial code1739 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1728).take 12 = [[19, 290, 308, 561, 561], [19, 291, 307, 560, 562], [19, 291, 307, 561, 561], [20, 288, 304, 560, 567], [20, 288, 304, 561, 566], [20, 288, 304, 562, 565], [20, 288, 304, 563, 564], [20, 288, 305, 560, 566], [20, 288, 305, 561, 565], [20, 288, 305, 562, 564], [20, 288, 305, 563, 563], [20, 288, 306, 560, 565]] :=
  Eq.refl [[19, 290, 308, 561, 561], [19, 291, 307, 560, 562], [19, 291, 307, 561, 561], [20, 288, 304, 560, 567], [20, 288, 304, 561, 566], [20, 288, 304, 562, 565], [20, 288, 304, 563, 564], [20, 288, 305, 560, 566], [20, 288, 305, 561, 565], [20, 288, 305, 562, 564], [20, 288, 305, 563, 563], [20, 288, 306, 560, 565]]

theorem slice1728 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1728 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1728 (MostafaFinal.strict_of_compact code1728 adj1728 witness1728
    scaled1728 6 adjChecked1728.symm bfs1728 scores1728 margin1728)
  (scoresOn_cons decoded1729 (MostafaFinal.strict_of_compact code1729 adj1729 witness1729
    scaled1729 2 adjChecked1729.symm bfs1729 scores1729 margin1729)
  (scoresOn_cons decoded1730 (MostafaFinal.strict_of_compact code1730 adj1730 witness1730
    scaled1730 6 adjChecked1730.symm bfs1730 scores1730 margin1730)
  (scoresOn_cons decoded1731 (MostafaFinal.strict_of_compact code1731 adj1731 witness1731
    scaled1731 2 adjChecked1731.symm bfs1731 scores1731 margin1731)
  (scoresOn_cons decoded1732 (MostafaFinal.strict_of_compact code1732 adj1732 witness1732
    scaled1732 2 adjChecked1732.symm bfs1732 scores1732 margin1732)
  (scoresOn_cons decoded1733 (MostafaFinal.strict_of_compact code1733 adj1733 witness1733
    scaled1733 2 adjChecked1733.symm bfs1733 scores1733 margin1733)
  (scoresOn_cons decoded1734 (MostafaFinal.strict_of_compact code1734 adj1734 witness1734
    scaled1734 2 adjChecked1734.symm bfs1734 scores1734 margin1734)
  (scoresOn_cons decoded1735 (MostafaFinal.strict_of_compact code1735 adj1735 witness1735
    scaled1735 6 adjChecked1735.symm bfs1735 scores1735 margin1735)
  (scoresOn_cons decoded1736 (MostafaFinal.strict_of_compact code1736 adj1736 witness1736
    scaled1736 2 adjChecked1736.symm bfs1736 scores1736 margin1736)
  (scoresOn_cons decoded1737 (MostafaFinal.strict_of_compact code1737 adj1737 witness1737
    scaled1737 6 adjChecked1737.symm bfs1737 scores1737 margin1737)
  (scoresOn_cons decoded1738 (MostafaFinal.strict_of_compact code1738 adj1738 witness1738
    scaled1738 2 adjChecked1738.symm bfs1738 scores1738 margin1738)
  (scoresOn_cons decoded1739 (MostafaFinal.strict_of_compact code1739 adj1739 witness1739
    scaled1739 2 adjChecked1739.symm bfs1739 scores1739 margin1739)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1728N12
