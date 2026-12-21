/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1656N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1656 through 1667. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1656N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1656 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 3, 4].get⟩

private def adj1656 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 11], [2, 4], [7, 10, 14], [2, 6], [4, 9], [8, 10], [6, 9], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1656 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1656 : Vector Nat 15 := #v[0, 26, 79, 48, 54, 42, 54, 42, 18, 13, 18, 24, 14, 14, 24]

private theorem bfs1656 : bfsCheck 15 (adjData adj1656) (witnessData witness1656) = true := Eq.refl true

private theorem scores1656 : scoresCheck 15 2 (witnessData witness1656) scaled1656.toList = true := Eq.refl true

private theorem margin1656 : marginCheck 15 (adjData adj1656) scaled1656.toList = true := Eq.refl true

private def vertices1656 : Vector code1656.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1656.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1656.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1656.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1656.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1656.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1656.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1656.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1656.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1656.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1656.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1656.extra 4))⟩]

private def edges1656 : List (code1656.Vertex × code1656.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1656.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1656.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1656.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1656.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1656.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1656.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1656.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1656.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1656.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1656.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1656.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1656.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1656.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1656.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1656.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1656.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1656.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1656.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1656.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1656.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1656.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1656.extra 4))⟩, Sum.inl 3)]

private theorem increasing1656 : MostafaCompact.increasing (vertices1656.toList.map (vertexKey code1656)) = true := Eq.refl true

private theorem verticesChecked1656 : (letI := codeOrder code1656; vertexVector code1656.Vertex) = vertices1656 :=
  vertexVector_of_increasing code1656 vertices1656 increasing1656

private theorem edgesChecked1656 : ((orderedEdges code1656) == edges1656) = true := Eq.refl true

private theorem adjRaw1656 : ((predecessorsFrom code1656 vertices1656 edges1656).toList == adj1656.toList) = true := Eq.refl true

private theorem adjChecked1656 : (letI := codeOrder code1656; indexedPredecessors code1656.graph) = adj1656 := by
  rw [← predecessorsFrom_eq, verticesChecked1656, beq_iff_eq.mp edgesChecked1656]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1656)

private theorem serial1656 : serialCode code1656 = [18, 289, 305, 563, 564] := Eq.refl [18, 289, 305, 563, 564]

private theorem decoded1656 : decodeKey 4 [18, 289, 305, 563, 564] = some code1656 := by
  rw [← serial1656]
  exact decodeKey_serial code1656 (by decide) (by decide +kernel)

private def code1657 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 0, 6].get⟩

private def adj1657 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 8, 14], [2, 8], [6, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [6, 13]]

private def witness1657 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 3), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (4, 2), (6, 3), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 3), (8, 3), (6, 3), (7, 3), (4, 2), (5, 2), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1657 : Vector Nat 15 := #v[0, 78, 218, 144, 227, 159, 182, 71, 81, 117, 75, 38, 32, 63, 105]

private theorem bfs1657 : bfsCheck 15 (adjData adj1657) (witnessData witness1657) = true := Eq.refl true

private theorem scores1657 : scoresCheck 15 6 (witnessData witness1657) scaled1657.toList = true := Eq.refl true

private theorem margin1657 : marginCheck 15 (adjData adj1657) scaled1657.toList = true := Eq.refl true

private def vertices1657 : Vector code1657.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1657.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1657.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1657.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1657.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1657.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1657.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1657.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1657.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1657.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1657.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1657.extra 4))⟩]

private def edges1657 : List (code1657.Vertex × code1657.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1657.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1657.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1657.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1657.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1657.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1657.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1657.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1657.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1657.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1657.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1657.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1657.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1657.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1657.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1657.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1657.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1657.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1657.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1657.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1657.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1657.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1657.extra 4))⟩, Sum.inl 3)]

private theorem increasing1657 : MostafaCompact.increasing (vertices1657.toList.map (vertexKey code1657)) = true := Eq.refl true

private theorem verticesChecked1657 : (letI := codeOrder code1657; vertexVector code1657.Vertex) = vertices1657 :=
  vertexVector_of_increasing code1657 vertices1657 increasing1657

private theorem edgesChecked1657 : ((orderedEdges code1657) == edges1657) = true := Eq.refl true

private theorem adjRaw1657 : ((predecessorsFrom code1657 vertices1657 edges1657).toList == adj1657.toList) = true := Eq.refl true

private theorem adjChecked1657 : (letI := codeOrder code1657; indexedPredecessors code1657.graph) = adj1657 := by
  rw [← predecessorsFrom_eq, verticesChecked1657, beq_iff_eq.mp edgesChecked1657]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1657)

private theorem serial1657 : serialCode code1657 = [18, 289, 306, 560, 566] := Eq.refl [18, 289, 306, 560, 566]

private theorem decoded1657 : decodeKey 4 [18, 289, 306, 560, 566] = some code1657 := by
  rw [← serial1657]
  exact decodeKey_serial code1657 (by decide) (by decide +kernel)

private def code1658 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 1, 5].get⟩

private def adj1658 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 10], [2, 4], [8, 9, 14], [2, 8], [6, 7], [4, 6], [4, 11], [10, 12], [11, 13], [12, 14], [6, 13]]

private def witness1658 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (4, 2), (5, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 2), (5, 2), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1658 : Vector Nat 15 := #v[0, 26, 76, 48, 62, 46, 50, 34, 34, 19, 33, 20, 11, 14, 27]

private theorem bfs1658 : bfsCheck 15 (adjData adj1658) (witnessData witness1658) = true := Eq.refl true

private theorem scores1658 : scoresCheck 15 2 (witnessData witness1658) scaled1658.toList = true := Eq.refl true

private theorem margin1658 : marginCheck 15 (adjData adj1658) scaled1658.toList = true := Eq.refl true

private def vertices1658 : Vector code1658.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1658.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1658.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1658.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1658.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1658.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1658.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1658.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1658.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1658.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1658.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1658.extra 4))⟩]

private def edges1658 : List (code1658.Vertex × code1658.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1658.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1658.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1658.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1658.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1658.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1658.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1658.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1658.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1658.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1658.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1658.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1658.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1658.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1658.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1658.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1658.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1658.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1658.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1658.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1658.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1658.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1658.extra 4))⟩, Sum.inl 3)]

private theorem increasing1658 : MostafaCompact.increasing (vertices1658.toList.map (vertexKey code1658)) = true := Eq.refl true

private theorem verticesChecked1658 : (letI := codeOrder code1658; vertexVector code1658.Vertex) = vertices1658 :=
  vertexVector_of_increasing code1658 vertices1658 increasing1658

private theorem edgesChecked1658 : ((orderedEdges code1658) == edges1658) = true := Eq.refl true

private theorem adjRaw1658 : ((predecessorsFrom code1658 vertices1658 edges1658).toList == adj1658.toList) = true := Eq.refl true

private theorem adjChecked1658 : (letI := codeOrder code1658; indexedPredecessors code1658.graph) = adj1658 := by
  rw [← predecessorsFrom_eq, verticesChecked1658, beq_iff_eq.mp edgesChecked1658]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1658)

private theorem serial1658 : serialCode code1658 = [18, 289, 306, 561, 565] := Eq.refl [18, 289, 306, 561, 565]

private theorem decoded1658 : decodeKey 4 [18, 289, 306, 561, 565] = some code1658 := by
  rw [← serial1658]
  exact decodeKey_serial code1658 (by decide) (by decide +kernel)

private def code1659 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 2, 4].get⟩

private def adj1659 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 11], [2, 4], [8, 10, 14], [2, 8], [6, 7], [4, 10], [6, 9], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1659 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 3), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 2), (5, 3), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1659 : Vector Nat 15 := #v[0, 78, 238, 144, 176, 143, 140, 112, 107, 55, 46, 80, 49, 40, 62]

private theorem bfs1659 : bfsCheck 15 (adjData adj1659) (witnessData witness1659) = true := Eq.refl true

private theorem scores1659 : scoresCheck 15 6 (witnessData witness1659) scaled1659.toList = true := Eq.refl true

private theorem margin1659 : marginCheck 15 (adjData adj1659) scaled1659.toList = true := Eq.refl true

private def vertices1659 : Vector code1659.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1659.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1659.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1659.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1659.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1659.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1659.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1659.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1659.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1659.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1659.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1659.extra 4))⟩]

private def edges1659 : List (code1659.Vertex × code1659.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1659.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1659.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1659.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1659.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1659.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1659.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1659.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1659.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1659.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1659.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1659.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1659.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1659.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1659.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1659.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1659.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1659.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1659.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1659.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1659.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1659.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1659.extra 4))⟩, Sum.inl 3)]

private theorem increasing1659 : MostafaCompact.increasing (vertices1659.toList.map (vertexKey code1659)) = true := Eq.refl true

private theorem verticesChecked1659 : (letI := codeOrder code1659; vertexVector code1659.Vertex) = vertices1659 :=
  vertexVector_of_increasing code1659 vertices1659 increasing1659

private theorem edgesChecked1659 : ((orderedEdges code1659) == edges1659) = true := Eq.refl true

private theorem adjRaw1659 : ((predecessorsFrom code1659 vertices1659 edges1659).toList == adj1659.toList) = true := Eq.refl true

private theorem adjChecked1659 : (letI := codeOrder code1659; indexedPredecessors code1659.graph) = adj1659 := by
  rw [← predecessorsFrom_eq, verticesChecked1659, beq_iff_eq.mp edgesChecked1659]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1659)

private theorem serial1659 : serialCode code1659 = [18, 289, 306, 562, 564] := Eq.refl [18, 289, 306, 562, 564]

private theorem decoded1659 : decodeKey 4 [18, 289, 306, 562, 564] = some code1659 := by
  rw [← serial1659]
  exact decodeKey_serial code1659 (by decide) (by decide +kernel)

private def code1660 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 3, 3].get⟩

private def adj1660 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 12], [2, 4], [8, 11, 14], [2, 8], [6, 7], [4, 10], [9, 11], [6, 10], [4, 13], [12, 14], [6, 13]]

private def witness1660 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1660 : Vector Nat 15 := #v[0, 26, 80, 48, 57, 48, 45, 38, 36, 21, 13, 15, 21, 13, 15]

private theorem bfs1660 : bfsCheck 15 (adjData adj1660) (witnessData witness1660) = true := Eq.refl true

private theorem scores1660 : scoresCheck 15 2 (witnessData witness1660) scaled1660.toList = true := Eq.refl true

private theorem margin1660 : marginCheck 15 (adjData adj1660) scaled1660.toList = true := Eq.refl true

private def vertices1660 : Vector code1660.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1660.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1660.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1660.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1660.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1660.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1660.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1660.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1660.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1660.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1660.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1660.extra 4))⟩]

private def edges1660 : List (code1660.Vertex × code1660.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1660.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1660.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1660.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1660.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1660.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1660.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1660.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1660.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1660.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1660.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1660.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1660.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1660.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1660.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1660.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1660.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1660.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1660.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1660.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1660.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1660.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1660.extra 4))⟩, Sum.inl 3)]

private theorem increasing1660 : MostafaCompact.increasing (vertices1660.toList.map (vertexKey code1660)) = true := Eq.refl true

private theorem verticesChecked1660 : (letI := codeOrder code1660; vertexVector code1660.Vertex) = vertices1660 :=
  vertexVector_of_increasing code1660 vertices1660 increasing1660

private theorem edgesChecked1660 : ((orderedEdges code1660) == edges1660) = true := Eq.refl true

private theorem adjRaw1660 : ((predecessorsFrom code1660 vertices1660 edges1660).toList == adj1660.toList) = true := Eq.refl true

private theorem adjChecked1660 : (letI := codeOrder code1660; indexedPredecessors code1660.graph) = adj1660 := by
  rw [← predecessorsFrom_eq, verticesChecked1660, beq_iff_eq.mp edgesChecked1660]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1660)

private theorem serial1660 : serialCode code1660 = [18, 289, 306, 563, 563] := Eq.refl [18, 289, 306, 563, 563]

private theorem decoded1660 : decodeKey 4 [18, 289, 306, 563, 563] = some code1660 := by
  rw [← serial1660]
  exact decodeKey_serial code1660 (by decide) (by decide +kernel)

private def code1661 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 0, 5].get⟩

private def adj1661 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 10], [2, 4], [4, 9, 14], [2, 8], [7, 9], [6, 8], [4, 11], [10, 12], [11, 13], [12, 14], [6, 13]]

private def witness1661 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1661 : Vector Nat 15 := #v[0, 26, 77, 48, 81, 63, 57, 18, 17, 21, 33, 17, 6, 11, 27]

private theorem bfs1661 : bfsCheck 15 (adjData adj1661) (witnessData witness1661) = true := Eq.refl true

private theorem scores1661 : scoresCheck 15 2 (witnessData witness1661) scaled1661.toList = true := Eq.refl true

private theorem margin1661 : marginCheck 15 (adjData adj1661) scaled1661.toList = true := Eq.refl true

private def vertices1661 : Vector code1661.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1661.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1661.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1661.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1661.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1661.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1661.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1661.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1661.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1661.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1661.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1661.extra 4))⟩]

private def edges1661 : List (code1661.Vertex × code1661.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1661.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1661.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1661.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1661.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1661.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1661.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1661.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1661.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1661.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1661.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1661.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1661.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1661.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1661.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1661.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1661.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1661.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1661.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1661.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1661.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1661.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1661.extra 4))⟩, Sum.inl 3)]

private theorem increasing1661 : MostafaCompact.increasing (vertices1661.toList.map (vertexKey code1661)) = true := Eq.refl true

private theorem verticesChecked1661 : (letI := codeOrder code1661; vertexVector code1661.Vertex) = vertices1661 :=
  vertexVector_of_increasing code1661 vertices1661 increasing1661

private theorem edgesChecked1661 : ((orderedEdges code1661) == edges1661) = true := Eq.refl true

private theorem adjRaw1661 : ((predecessorsFrom code1661 vertices1661 edges1661).toList == adj1661.toList) = true := Eq.refl true

private theorem adjChecked1661 : (letI := codeOrder code1661; indexedPredecessors code1661.graph) = adj1661 := by
  rw [← predecessorsFrom_eq, verticesChecked1661, beq_iff_eq.mp edgesChecked1661]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1661)

private theorem serial1661 : serialCode code1661 = [18, 289, 307, 560, 565] := Eq.refl [18, 289, 307, 560, 565]

private theorem decoded1661 : decodeKey 4 [18, 289, 307, 560, 565] = some code1661 := by
  rw [← serial1661]
  exact decodeKey_serial code1661 (by decide) (by decide +kernel)

private def code1662 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 1, 4].get⟩

private def adj1662 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 10, 11], [2, 4], [9, 10, 14], [2, 8], [7, 9], [6, 8], [4, 6], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1662 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1662 : Vector Nat 15 := #v[0, 26, 80, 48, 68, 57, 44, 29, 26, 27, 25, 28, 16, 10, 16]

private theorem bfs1662 : bfsCheck 15 (adjData adj1662) (witnessData witness1662) = true := Eq.refl true

private theorem scores1662 : scoresCheck 15 2 (witnessData witness1662) scaled1662.toList = true := Eq.refl true

private theorem margin1662 : marginCheck 15 (adjData adj1662) scaled1662.toList = true := Eq.refl true

private def vertices1662 : Vector code1662.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1662.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1662.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1662.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1662.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1662.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1662.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1662.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1662.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1662.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1662.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1662.extra 4))⟩]

private def edges1662 : List (code1662.Vertex × code1662.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1662.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1662.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1662.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1662.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1662.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1662.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1662.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1662.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1662.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1662.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1662.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1662.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1662.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1662.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1662.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1662.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1662.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1662.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1662.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1662.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1662.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1662.extra 4))⟩, Sum.inl 3)]

private theorem increasing1662 : MostafaCompact.increasing (vertices1662.toList.map (vertexKey code1662)) = true := Eq.refl true

private theorem verticesChecked1662 : (letI := codeOrder code1662; vertexVector code1662.Vertex) = vertices1662 :=
  vertexVector_of_increasing code1662 vertices1662 increasing1662

private theorem edgesChecked1662 : ((orderedEdges code1662) == edges1662) = true := Eq.refl true

private theorem adjRaw1662 : ((predecessorsFrom code1662 vertices1662 edges1662).toList == adj1662.toList) = true := Eq.refl true

private theorem adjChecked1662 : (letI := codeOrder code1662; indexedPredecessors code1662.graph) = adj1662 := by
  rw [← predecessorsFrom_eq, verticesChecked1662, beq_iff_eq.mp edgesChecked1662]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1662)

private theorem serial1662 : serialCode code1662 = [18, 289, 307, 561, 564] := Eq.refl [18, 289, 307, 561, 564]

private theorem decoded1662 : decodeKey 4 [18, 289, 307, 561, 564] = some code1662 := by
  rw [← serial1662]
  exact decodeKey_serial code1662 (by decide) (by decide +kernel)

private def code1663 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 2, 3].get⟩

private def adj1663 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 10, 12], [2, 4], [9, 11, 14], [2, 8], [7, 9], [6, 8], [4, 11], [6, 10], [4, 13], [12, 14], [6, 13]]

private def witness1663 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (6, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1663 : Vector Nat 15 := #v[0, 26, 82, 48, 60, 54, 36, 35, 31, 30, 20, 14, 23, 15, 14]

private theorem bfs1663 : bfsCheck 15 (adjData adj1663) (witnessData witness1663) = true := Eq.refl true

private theorem scores1663 : scoresCheck 15 2 (witnessData witness1663) scaled1663.toList = true := Eq.refl true

private theorem margin1663 : marginCheck 15 (adjData adj1663) scaled1663.toList = true := Eq.refl true

private def vertices1663 : Vector code1663.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1663.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1663.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1663.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1663.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1663.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1663.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1663.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1663.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1663.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1663.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1663.extra 4))⟩]

private def edges1663 : List (code1663.Vertex × code1663.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1663.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1663.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1663.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1663.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1663.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1663.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1663.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1663.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1663.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1663.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1663.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1663.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1663.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1663.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1663.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1663.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1663.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1663.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1663.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1663.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1663.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1663.extra 4))⟩, Sum.inl 3)]

private theorem increasing1663 : MostafaCompact.increasing (vertices1663.toList.map (vertexKey code1663)) = true := Eq.refl true

private theorem verticesChecked1663 : (letI := codeOrder code1663; vertexVector code1663.Vertex) = vertices1663 :=
  vertexVector_of_increasing code1663 vertices1663 increasing1663

private theorem edgesChecked1663 : ((orderedEdges code1663) == edges1663) = true := Eq.refl true

private theorem adjRaw1663 : ((predecessorsFrom code1663 vertices1663 edges1663).toList == adj1663.toList) = true := Eq.refl true

private theorem adjChecked1663 : (letI := codeOrder code1663; indexedPredecessors code1663.graph) = adj1663 := by
  rw [← predecessorsFrom_eq, verticesChecked1663, beq_iff_eq.mp edgesChecked1663]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1663)

private theorem serial1663 : serialCode code1663 = [18, 289, 307, 562, 563] := Eq.refl [18, 289, 307, 562, 563]

private theorem decoded1663 : decodeKey 4 [18, 289, 307, 562, 563] = some code1663 := by
  rw [← serial1663]
  exact decodeKey_serial code1663 (by decide) (by decide +kernel)

private def code1664 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 4, 0, 4].get⟩

private def adj1664 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 11], [2, 4], [4, 10, 14], [2, 8], [7, 9], [8, 10], [6, 9], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1664 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 2), (5, 1), (6, 3), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (4, 2), (2, 1), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1664 : Vector Nat 15 := #v[0, 78, 249, 144, 233, 192, 170, 77, 59, 60, 75, 75, 29, 20, 57]

private theorem bfs1664 : bfsCheck 15 (adjData adj1664) (witnessData witness1664) = true := Eq.refl true

private theorem scores1664 : scoresCheck 15 6 (witnessData witness1664) scaled1664.toList = true := Eq.refl true

private theorem margin1664 : marginCheck 15 (adjData adj1664) scaled1664.toList = true := Eq.refl true

private def vertices1664 : Vector code1664.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1664.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1664.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1664.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1664.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1664.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1664.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1664.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1664.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1664.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1664.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1664.extra 4))⟩]

private def edges1664 : List (code1664.Vertex × code1664.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1664.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1664.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1664.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1664.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1664.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1664.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1664.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1664.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1664.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1664.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1664.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1664.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1664.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1664.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1664.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1664.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1664.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1664.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1664.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1664.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1664.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1664.extra 4))⟩, Sum.inl 3)]

private theorem increasing1664 : MostafaCompact.increasing (vertices1664.toList.map (vertexKey code1664)) = true := Eq.refl true

private theorem verticesChecked1664 : (letI := codeOrder code1664; vertexVector code1664.Vertex) = vertices1664 :=
  vertexVector_of_increasing code1664 vertices1664 increasing1664

private theorem edgesChecked1664 : ((orderedEdges code1664) == edges1664) = true := Eq.refl true

private theorem adjRaw1664 : ((predecessorsFrom code1664 vertices1664 edges1664).toList == adj1664.toList) = true := Eq.refl true

private theorem adjChecked1664 : (letI := codeOrder code1664; indexedPredecessors code1664.graph) = adj1664 := by
  rw [← predecessorsFrom_eq, verticesChecked1664, beq_iff_eq.mp edgesChecked1664]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1664)

private theorem serial1664 : serialCode code1664 = [18, 289, 308, 560, 564] := Eq.refl [18, 289, 308, 560, 564]

private theorem decoded1664 : decodeKey 4 [18, 289, 308, 560, 564] = some code1664 := by
  rw [← serial1664]
  exact decodeKey_serial code1664 (by decide) (by decide +kernel)

private def code1665 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 4, 1, 3].get⟩

private def adj1665 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 11, 12], [2, 4], [10, 11, 14], [2, 8], [7, 9], [8, 10], [6, 9], [4, 6], [4, 13], [12, 14], [6, 13]]

private def witness1665 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (7, 1), (6, 1), (6, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 2), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (4, 2), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1665 : Vector Nat 15 := #v[0, 26, 84, 48, 66, 60, 39, 32, 26, 24, 24, 27, 21, 11, 12]

private theorem bfs1665 : bfsCheck 15 (adjData adj1665) (witnessData witness1665) = true := Eq.refl true

private theorem scores1665 : scoresCheck 15 2 (witnessData witness1665) scaled1665.toList = true := Eq.refl true

private theorem margin1665 : marginCheck 15 (adjData adj1665) scaled1665.toList = true := Eq.refl true

private def vertices1665 : Vector code1665.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1665.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1665.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1665.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1665.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1665.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1665.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1665.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1665.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1665.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1665.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1665.extra 4))⟩]

private def edges1665 : List (code1665.Vertex × code1665.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1665.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1665.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1665.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1665.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1665.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1665.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1665.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1665.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1665.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1665.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1665.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1665.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1665.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1665.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1665.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1665.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1665.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1665.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1665.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1665.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1665.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1665.extra 4))⟩, Sum.inl 3)]

private theorem increasing1665 : MostafaCompact.increasing (vertices1665.toList.map (vertexKey code1665)) = true := Eq.refl true

private theorem verticesChecked1665 : (letI := codeOrder code1665; vertexVector code1665.Vertex) = vertices1665 :=
  vertexVector_of_increasing code1665 vertices1665 increasing1665

private theorem edgesChecked1665 : ((orderedEdges code1665) == edges1665) = true := Eq.refl true

private theorem adjRaw1665 : ((predecessorsFrom code1665 vertices1665 edges1665).toList == adj1665.toList) = true := Eq.refl true

private theorem adjChecked1665 : (letI := codeOrder code1665; indexedPredecessors code1665.graph) = adj1665 := by
  rw [← predecessorsFrom_eq, verticesChecked1665, beq_iff_eq.mp edgesChecked1665]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1665)

private theorem serial1665 : serialCode code1665 = [18, 289, 308, 561, 563] := Eq.refl [18, 289, 308, 561, 563]

private theorem decoded1665 : decodeKey 4 [18, 289, 308, 561, 563] = some code1665 := by
  rw [← serial1665]
  exact decodeKey_serial code1665 (by decide) (by decide +kernel)

private def code1666 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 4, 2, 2].get⟩

private def adj1666 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 11, 13], [2, 4], [10, 12, 14], [2, 8], [7, 9], [8, 10], [6, 9], [4, 12], [6, 11], [4, 14], [6, 13]]

private def witness1666 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (8, 3), (4, 1), (5, 1), (6, 1), (7, 1), (6, 1), (7, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (7, 3), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (5, 3), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (6, 3), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 3), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(8, 3), (7, 3), (5, 3), (6, 3), (3, 2), (4, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 3), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 2), (5, 3), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1666 : Vector Nat 15 := #v[0, 78, 256, 144, 182, 174, 98, 108, 90, 82, 78, 63, 45, 63, 45]

private theorem bfs1666 : bfsCheck 15 (adjData adj1666) (witnessData witness1666) = true := Eq.refl true

private theorem scores1666 : scoresCheck 15 6 (witnessData witness1666) scaled1666.toList = true := Eq.refl true

private theorem margin1666 : marginCheck 15 (adjData adj1666) scaled1666.toList = true := Eq.refl true

private def vertices1666 : Vector code1666.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1666.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1666.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1666.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1666.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1666.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1666.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1666.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1666.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1666.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1666.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1666.extra 4))⟩]

private def edges1666 : List (code1666.Vertex × code1666.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1666.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1666.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1666.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1666.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1666.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1666.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1666.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1666.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1666.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1666.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1666.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1666.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1666.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1666.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1666.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1666.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1666.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1666.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1666.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1666.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1666.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1666.extra 4))⟩, Sum.inl 3)]

private theorem increasing1666 : MostafaCompact.increasing (vertices1666.toList.map (vertexKey code1666)) = true := Eq.refl true

private theorem verticesChecked1666 : (letI := codeOrder code1666; vertexVector code1666.Vertex) = vertices1666 :=
  vertexVector_of_increasing code1666 vertices1666 increasing1666

private theorem edgesChecked1666 : ((orderedEdges code1666) == edges1666) = true := Eq.refl true

private theorem adjRaw1666 : ((predecessorsFrom code1666 vertices1666 edges1666).toList == adj1666.toList) = true := Eq.refl true

private theorem adjChecked1666 : (letI := codeOrder code1666; indexedPredecessors code1666.graph) = adj1666 := by
  rw [← predecessorsFrom_eq, verticesChecked1666, beq_iff_eq.mp edgesChecked1666]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1666)

private theorem serial1666 : serialCode code1666 = [18, 289, 308, 562, 562] := Eq.refl [18, 289, 308, 562, 562]

private theorem decoded1666 : decodeKey 4 [18, 289, 308, 562, 562] = some code1666 := by
  rw [← serial1666]
  exact decodeKey_serial code1666 (by decide) (by decide +kernel)

private def code1667 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 5, 0, 3].get⟩

private def adj1667 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 12], [2, 4], [4, 11, 14], [2, 8], [7, 9], [8, 10], [9, 11], [6, 10], [4, 13], [12, 14], [6, 13]]

private def witness1667 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1667 : Vector Nat 15 := #v[0, 26, 87, 48, 71, 63, 53, 33, 24, 21, 21, 27, 15, 2, 9]

private theorem bfs1667 : bfsCheck 15 (adjData adj1667) (witnessData witness1667) = true := Eq.refl true

private theorem scores1667 : scoresCheck 15 2 (witnessData witness1667) scaled1667.toList = true := Eq.refl true

private theorem margin1667 : marginCheck 15 (adjData adj1667) scaled1667.toList = true := Eq.refl true

private def vertices1667 : Vector code1667.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1667.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1667.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1667.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1667.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1667.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1667.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1667.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1667.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1667.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1667.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1667.extra 4))⟩]

private def edges1667 : List (code1667.Vertex × code1667.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1667.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1667.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1667.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1667.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1667.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1667.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1667.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1667.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1667.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1667.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1667.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1667.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1667.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1667.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1667.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1667.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1667.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1667.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1667.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1667.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1667.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1667.extra 4))⟩, Sum.inl 3)]

private theorem increasing1667 : MostafaCompact.increasing (vertices1667.toList.map (vertexKey code1667)) = true := Eq.refl true

private theorem verticesChecked1667 : (letI := codeOrder code1667; vertexVector code1667.Vertex) = vertices1667 :=
  vertexVector_of_increasing code1667 vertices1667 increasing1667

private theorem edgesChecked1667 : ((orderedEdges code1667) == edges1667) = true := Eq.refl true

private theorem adjRaw1667 : ((predecessorsFrom code1667 vertices1667 edges1667).toList == adj1667.toList) = true := Eq.refl true

private theorem adjChecked1667 : (letI := codeOrder code1667; indexedPredecessors code1667.graph) = adj1667 := by
  rw [← predecessorsFrom_eq, verticesChecked1667, beq_iff_eq.mp edgesChecked1667]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1667)

private theorem serial1667 : serialCode code1667 = [18, 289, 309, 560, 563] := Eq.refl [18, 289, 309, 560, 563]

private theorem decoded1667 : decodeKey 4 [18, 289, 309, 560, 563] = some code1667 := by
  rw [← serial1667]
  exact decodeKey_serial code1667 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1656).take 12 = [[18, 289, 305, 563, 564], [18, 289, 306, 560, 566], [18, 289, 306, 561, 565], [18, 289, 306, 562, 564], [18, 289, 306, 563, 563], [18, 289, 307, 560, 565], [18, 289, 307, 561, 564], [18, 289, 307, 562, 563], [18, 289, 308, 560, 564], [18, 289, 308, 561, 563], [18, 289, 308, 562, 562], [18, 289, 309, 560, 563]] :=
  Eq.refl [[18, 289, 305, 563, 564], [18, 289, 306, 560, 566], [18, 289, 306, 561, 565], [18, 289, 306, 562, 564], [18, 289, 306, 563, 563], [18, 289, 307, 560, 565], [18, 289, 307, 561, 564], [18, 289, 307, 562, 563], [18, 289, 308, 560, 564], [18, 289, 308, 561, 563], [18, 289, 308, 562, 562], [18, 289, 309, 560, 563]]

theorem slice1656 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1656 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1656 (MostafaFinal.strict_of_compact code1656 adj1656 witness1656
    scaled1656 2 adjChecked1656.symm bfs1656 scores1656 margin1656)
  (scoresOn_cons decoded1657 (MostafaFinal.strict_of_compact code1657 adj1657 witness1657
    scaled1657 6 adjChecked1657.symm bfs1657 scores1657 margin1657)
  (scoresOn_cons decoded1658 (MostafaFinal.strict_of_compact code1658 adj1658 witness1658
    scaled1658 2 adjChecked1658.symm bfs1658 scores1658 margin1658)
  (scoresOn_cons decoded1659 (MostafaFinal.strict_of_compact code1659 adj1659 witness1659
    scaled1659 6 adjChecked1659.symm bfs1659 scores1659 margin1659)
  (scoresOn_cons decoded1660 (MostafaFinal.strict_of_compact code1660 adj1660 witness1660
    scaled1660 2 adjChecked1660.symm bfs1660 scores1660 margin1660)
  (scoresOn_cons decoded1661 (MostafaFinal.strict_of_compact code1661 adj1661 witness1661
    scaled1661 2 adjChecked1661.symm bfs1661 scores1661 margin1661)
  (scoresOn_cons decoded1662 (MostafaFinal.strict_of_compact code1662 adj1662 witness1662
    scaled1662 2 adjChecked1662.symm bfs1662 scores1662 margin1662)
  (scoresOn_cons decoded1663 (MostafaFinal.strict_of_compact code1663 adj1663 witness1663
    scaled1663 2 adjChecked1663.symm bfs1663 scores1663 margin1663)
  (scoresOn_cons decoded1664 (MostafaFinal.strict_of_compact code1664 adj1664 witness1664
    scaled1664 6 adjChecked1664.symm bfs1664 scores1664 margin1664)
  (scoresOn_cons decoded1665 (MostafaFinal.strict_of_compact code1665 adj1665 witness1665
    scaled1665 2 adjChecked1665.symm bfs1665 scores1665 margin1665)
  (scoresOn_cons decoded1666 (MostafaFinal.strict_of_compact code1666 adj1666 witness1666
    scaled1666 6 adjChecked1666.symm bfs1666 scores1666 margin1666)
  (scoresOn_cons decoded1667 (MostafaFinal.strict_of_compact code1667 adj1667 witness1667
    scaled1667 2 adjChecked1667.symm bfs1667 scores1667 margin1667)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1656N12
