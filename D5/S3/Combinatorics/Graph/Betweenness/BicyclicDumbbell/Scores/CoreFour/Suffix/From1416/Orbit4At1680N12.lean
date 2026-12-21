/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1680N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1680 through 1691. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1680N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1680 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 5, 1, 1].get⟩

private def adj1680 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 12, 14], [2, 7], [12, 13, 14], [4, 5], [2, 9], [8, 10], [9, 11], [10, 13], [4, 6], [6, 11], [4, 6]]

private def witness1680 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (8, 2), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (5, 1), (5, 2), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 2), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 2), (4, 2), (0, 1), (3, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (5, 1), (5, 2), (2, 1), (4, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 2), (5, 1), (2, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 2), (5, 2), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled1680 : Vector Nat 15 := #v[0, 26, 88, 48, 47, 54, 29, 50, 44, 38, 34, 30, 13, 26, 13]

private theorem bfs1680 : bfsCheck 15 (adjData adj1680) (witnessData witness1680) = true := Eq.refl true

private theorem scores1680 : scoresCheck 15 2 (witnessData witness1680) scaled1680.toList = true := Eq.refl true

private theorem margin1680 : marginCheck 15 (adjData adj1680) scaled1680.toList = true := Eq.refl true

private def vertices1680 : Vector code1680.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1680.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1680.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1680.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1680.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1680.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1680.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1680.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1680.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1680.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1680.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1680.extra 4))⟩]

private def edges1680 : List (code1680.Vertex × code1680.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1680.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1680.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1680.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1680.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1680.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1680.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1680.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1680.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1680.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1680.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1680.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1680.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1680.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1680.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1680.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1680.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1680.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1680.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1680.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1680.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1680.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1680.extra 4))⟩, Sum.inl 3)]

private theorem increasing1680 : MostafaCompact.increasing (vertices1680.toList.map (vertexKey code1680)) = true := Eq.refl true

private theorem verticesChecked1680 : (letI := codeOrder code1680; vertexVector code1680.Vertex) = vertices1680 :=
  vertexVector_of_increasing code1680 vertices1680 increasing1680

private theorem edgesChecked1680 : ((orderedEdges code1680) == edges1680) = true := Eq.refl true

private theorem adjRaw1680 : ((predecessorsFrom code1680 vertices1680 edges1680).toList == adj1680.toList) = true := Eq.refl true

private theorem adjChecked1680 : (letI := codeOrder code1680; indexedPredecessors code1680.graph) = adj1680 := by
  rw [← predecessorsFrom_eq, verticesChecked1680, beq_iff_eq.mp edgesChecked1680]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1680)

private theorem serial1680 : serialCode code1680 = [18, 290, 309, 561, 561] := Eq.refl [18, 290, 309, 561, 561]

private theorem decoded1680 : decodeKey 4 [18, 290, 309, 561, 561] = some code1680 := by
  rw [← serial1680]
  exact decodeKey_serial code1680 (by decide) (by decide +kernel)

private def code1681 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 3, 3, 0, 3].get⟩

private def adj1681 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 9], [1, 2], [6, 8, 12], [2, 7], [4, 11, 14], [5, 8], [4, 7], [2, 10], [9, 11], [6, 10], [4, 13], [12, 14], [6, 13]]

private def witness1681 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (4, 1), (7, 1), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1681 : Vector Nat 15 := #v[0, 26, 78, 48, 50, 42, 50, 42, 42, 42, 42, 42, 12, 2, 12]

private theorem bfs1681 : bfsCheck 15 (adjData adj1681) (witnessData witness1681) = true := Eq.refl true

private theorem scores1681 : scoresCheck 15 2 (witnessData witness1681) scaled1681.toList = true := Eq.refl true

private theorem margin1681 : marginCheck 15 (adjData adj1681) scaled1681.toList = true := Eq.refl true

private def vertices1681 : Vector code1681.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1681.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1681.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1681.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1681.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1681.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1681.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1681.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1681.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1681.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1681.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1681.extra 4))⟩]

private def edges1681 : List (code1681.Vertex × code1681.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1681.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1681.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1681.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1681.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1681.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1681.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1681.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1681.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1681.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1681.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1681.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1681.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1681.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1681.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1681.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1681.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1681.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1681.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1681.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1681.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1681.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1681.extra 4))⟩, Sum.inl 3)]

private theorem increasing1681 : MostafaCompact.increasing (vertices1681.toList.map (vertexKey code1681)) = true := Eq.refl true

private theorem verticesChecked1681 : (letI := codeOrder code1681; vertexVector code1681.Vertex) = vertices1681 :=
  vertexVector_of_increasing code1681 vertices1681 increasing1681

private theorem edgesChecked1681 : ((orderedEdges code1681) == edges1681) = true := Eq.refl true

private theorem adjRaw1681 : ((predecessorsFrom code1681 vertices1681 edges1681).toList == adj1681.toList) = true := Eq.refl true

private theorem adjChecked1681 : (letI := codeOrder code1681; indexedPredecessors code1681.graph) = adj1681 := by
  rw [← predecessorsFrom_eq, verticesChecked1681, beq_iff_eq.mp edgesChecked1681]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1681)

private theorem serial1681 : serialCode code1681 = [18, 291, 307, 560, 563] := Eq.refl [18, 291, 307, 560, 563]

private theorem decoded1681 : decodeKey 4 [18, 291, 307, 560, 563] = some code1681 := by
  rw [← serial1681]
  exact decodeKey_serial code1681 (by decide) (by decide +kernel)

private def code1682 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 3, 3, 1, 2].get⟩

private def adj1682 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 9], [1, 2], [8, 12, 13], [2, 7], [11, 12, 14], [5, 8], [4, 7], [2, 10], [9, 11], [6, 10], [4, 6], [4, 14], [6, 13]]

private def witness1682 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (4, 1), (7, 1), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1), (8, 2), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 2), (7, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (5, 2), (0, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1682 : Vector Nat 15 := #v[0, 26, 82, 48, 41, 45, 41, 43, 41, 45, 43, 41, 16, 8, 8]

private theorem bfs1682 : bfsCheck 15 (adjData adj1682) (witnessData witness1682) = true := Eq.refl true

private theorem scores1682 : scoresCheck 15 2 (witnessData witness1682) scaled1682.toList = true := Eq.refl true

private theorem margin1682 : marginCheck 15 (adjData adj1682) scaled1682.toList = true := Eq.refl true

private def vertices1682 : Vector code1682.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1682.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1682.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1682.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1682.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1682.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1682.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1682.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1682.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1682.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1682.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1682.extra 4))⟩]

private def edges1682 : List (code1682.Vertex × code1682.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1682.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1682.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1682.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1682.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1682.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1682.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1682.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1682.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1682.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1682.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1682.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1682.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1682.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1682.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1682.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1682.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1682.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1682.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1682.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1682.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1682.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1682.extra 4))⟩, Sum.inl 3)]

private theorem increasing1682 : MostafaCompact.increasing (vertices1682.toList.map (vertexKey code1682)) = true := Eq.refl true

private theorem verticesChecked1682 : (letI := codeOrder code1682; vertexVector code1682.Vertex) = vertices1682 :=
  vertexVector_of_increasing code1682 vertices1682 increasing1682

private theorem edgesChecked1682 : ((orderedEdges code1682) == edges1682) = true := Eq.refl true

private theorem adjRaw1682 : ((predecessorsFrom code1682 vertices1682 edges1682).toList == adj1682.toList) = true := Eq.refl true

private theorem adjChecked1682 : (letI := codeOrder code1682; indexedPredecessors code1682.graph) = adj1682 := by
  rw [← predecessorsFrom_eq, verticesChecked1682, beq_iff_eq.mp edgesChecked1682]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1682)

private theorem serial1682 : serialCode code1682 = [18, 291, 307, 561, 562] := Eq.refl [18, 291, 307, 561, 562]

private theorem decoded1682 : decodeKey 4 [18, 291, 307, 561, 562] = some code1682 := by
  rw [← serial1682]
  exact decodeKey_serial code1682 (by decide) (by decide +kernel)

private def code1683 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 3, 4, 0, 2].get⟩

private def adj1683 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 9], [1, 2], [6, 8, 13], [2, 7], [4, 12, 14], [5, 8], [4, 7], [2, 10], [9, 11], [10, 12], [6, 11], [4, 14], [6, 13]]

private def witness1683 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (4, 1), (8, 2), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 3)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (3, 1), (7, 2), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 3), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (5, 2), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (6, 3), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(9, 3), (8, 3), (6, 3), (7, 3), (2, 2), (5, 2), (1, 1), (4, 2), (3, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1683 : Vector Nat 15 := #v[0, 78, 248, 144, 149, 153, 122, 147, 141, 119, 111, 105, 99, 20, 14]

private theorem bfs1683 : bfsCheck 15 (adjData adj1683) (witnessData witness1683) = true := Eq.refl true

private theorem scores1683 : scoresCheck 15 6 (witnessData witness1683) scaled1683.toList = true := Eq.refl true

private theorem margin1683 : marginCheck 15 (adjData adj1683) scaled1683.toList = true := Eq.refl true

private def vertices1683 : Vector code1683.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1683.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1683.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1683.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1683.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1683.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1683.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1683.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1683.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1683.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1683.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1683.extra 4))⟩]

private def edges1683 : List (code1683.Vertex × code1683.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1683.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1683.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1683.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1683.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1683.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1683.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1683.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1683.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1683.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1683.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1683.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1683.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1683.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1683.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1683.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1683.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1683.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1683.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1683.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1683.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1683.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1683.extra 4))⟩, Sum.inl 3)]

private theorem increasing1683 : MostafaCompact.increasing (vertices1683.toList.map (vertexKey code1683)) = true := Eq.refl true

private theorem verticesChecked1683 : (letI := codeOrder code1683; vertexVector code1683.Vertex) = vertices1683 :=
  vertexVector_of_increasing code1683 vertices1683 increasing1683

private theorem edgesChecked1683 : ((orderedEdges code1683) == edges1683) = true := Eq.refl true

private theorem adjRaw1683 : ((predecessorsFrom code1683 vertices1683 edges1683).toList == adj1683.toList) = true := Eq.refl true

private theorem adjChecked1683 : (letI := codeOrder code1683; indexedPredecessors code1683.graph) = adj1683 := by
  rw [← predecessorsFrom_eq, verticesChecked1683, beq_iff_eq.mp edgesChecked1683]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1683)

private theorem serial1683 : serialCode code1683 = [18, 291, 308, 560, 562] := Eq.refl [18, 291, 308, 560, 562]

private theorem decoded1683 : decodeKey 4 [18, 291, 308, 560, 562] = some code1683 := by
  rw [← serial1683]
  exact decodeKey_serial code1683 (by decide) (by decide +kernel)

private def code1684 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 3, 4, 1, 1].get⟩

private def adj1684 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 5, 9], [1, 2], [8, 13, 14], [2, 7], [12, 13, 14], [5, 8], [4, 7], [2, 10], [9, 11], [10, 12], [6, 11], [4, 6], [4, 6]]

private def witness1684 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (4, 1), (8, 1), (5, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (3, 1), (7, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 2), (2, 1), (1, 1), (5, 1), (5, 2), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 2), (5, 2), (0, 1), (4, 2), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (4, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 2), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 2), (4, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (4, 1), (2, 1), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 2), (5, 1), (1, 1), (5, 2), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1684 : Vector Nat 15 := #v[0, 26, 86, 48, 41, 52, 29, 48, 44, 44, 40, 36, 32, 10, 10]

private theorem bfs1684 : bfsCheck 15 (adjData adj1684) (witnessData witness1684) = true := Eq.refl true

private theorem scores1684 : scoresCheck 15 2 (witnessData witness1684) scaled1684.toList = true := Eq.refl true

private theorem margin1684 : marginCheck 15 (adjData adj1684) scaled1684.toList = true := Eq.refl true

private def vertices1684 : Vector code1684.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1684.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1684.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1684.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1684.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1684.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1684.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1684.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1684.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1684.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1684.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1684.extra 4))⟩]

private def edges1684 : List (code1684.Vertex × code1684.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1684.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1684.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1684.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1684.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1684.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1684.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1684.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1684.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1684.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1684.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1684.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1684.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1684.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1684.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1684.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1684.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1684.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1684.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1684.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1684.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1684.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1684.extra 4))⟩, Sum.inl 3)]

private theorem increasing1684 : MostafaCompact.increasing (vertices1684.toList.map (vertexKey code1684)) = true := Eq.refl true

private theorem verticesChecked1684 : (letI := codeOrder code1684; vertexVector code1684.Vertex) = vertices1684 :=
  vertexVector_of_increasing code1684 vertices1684 increasing1684

private theorem edgesChecked1684 : ((orderedEdges code1684) == edges1684) = true := Eq.refl true

private theorem adjRaw1684 : ((predecessorsFrom code1684 vertices1684 edges1684).toList == adj1684.toList) = true := Eq.refl true

private theorem adjChecked1684 : (letI := codeOrder code1684; indexedPredecessors code1684.graph) = adj1684 := by
  rw [← predecessorsFrom_eq, verticesChecked1684, beq_iff_eq.mp edgesChecked1684]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1684)

private theorem serial1684 : serialCode code1684 = [18, 291, 308, 561, 561] := Eq.refl [18, 291, 308, 561, 561]

private theorem decoded1684 : decodeKey 4 [18, 291, 308, 561, 561] = some code1684 := by
  rw [← serial1684]
  exact decodeKey_serial code1684 (by decide) (by decide +kernel)

private def code1685 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 0, 8].get⟩

private def adj1685 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 5, 7], [2, 4, 14], [2, 3], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1685 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (5, 2), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (5, 2), (4, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 1), (3, 1), (5, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1685 : Vector Nat 15 := #v[0, 26, 80, 48, 56, 56, 66, 46, 36, 26, 16, 16, 26, 36, 46]

private theorem bfs1685 : bfsCheck 15 (adjData adj1685) (witnessData witness1685) = true := Eq.refl true

private theorem scores1685 : scoresCheck 15 2 (witnessData witness1685) scaled1685.toList = true := Eq.refl true

private theorem margin1685 : marginCheck 15 (adjData adj1685) scaled1685.toList = true := Eq.refl true

private def vertices1685 : Vector code1685.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1685.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1685.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1685.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1685.extra 4))⟩]

private def edges1685 : List (code1685.Vertex × code1685.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1685.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1685.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1685.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1685.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1685.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1685.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1685.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1685.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1685.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1685.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1685.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1685.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1685.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1685.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1685.extra 4))⟩, Sum.inl 3)]

private theorem increasing1685 : MostafaCompact.increasing (vertices1685.toList.map (vertexKey code1685)) = true := Eq.refl true

private theorem verticesChecked1685 : (letI := codeOrder code1685; vertexVector code1685.Vertex) = vertices1685 :=
  vertexVector_of_increasing code1685 vertices1685 increasing1685

private theorem edgesChecked1685 : ((orderedEdges code1685) == edges1685) = true := Eq.refl true

private theorem adjRaw1685 : ((predecessorsFrom code1685 vertices1685 edges1685).toList == adj1685.toList) = true := Eq.refl true

private theorem adjChecked1685 : (letI := codeOrder code1685; indexedPredecessors code1685.graph) = adj1685 := by
  rw [← predecessorsFrom_eq, verticesChecked1685, beq_iff_eq.mp edgesChecked1685]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1685)

private theorem serial1685 : serialCode code1685 = [19, 288, 304, 560, 568] := Eq.refl [19, 288, 304, 560, 568]

private theorem decoded1685 : decodeKey 4 [19, 288, 304, 560, 568] = some code1685 := by
  rw [← serial1685]
  exact decodeKey_serial code1685 (by decide) (by decide +kernel)

private def code1686 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 1, 7].get⟩

private def adj1686 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 8], [2, 7, 14], [2, 3], [4, 5], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1686 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2), (3, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (2, 1), (1, 1), (3, 2), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (5, 3), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 1), (4, 1), (6, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (5, 3), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (2, 1), (4, 1), (3, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1686 : Vector Nat 15 := #v[0, 78, 266, 144, 171, 171, 198, 26, 124, 92, 60, 44, 60, 92, 124]

private theorem bfs1686 : bfsCheck 15 (adjData adj1686) (witnessData witness1686) = true := Eq.refl true

private theorem scores1686 : scoresCheck 15 6 (witnessData witness1686) scaled1686.toList = true := Eq.refl true

private theorem margin1686 : marginCheck 15 (adjData adj1686) scaled1686.toList = true := Eq.refl true

private def vertices1686 : Vector code1686.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1686.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1686.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1686.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1686.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1686.extra 4))⟩]

private def edges1686 : List (code1686.Vertex × code1686.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1686.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1686.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1686.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1686.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1686.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1686.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1686.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1686.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1686.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1686.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1686.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1686.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1686.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1686.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1686.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1686.extra 4))⟩, Sum.inl 3)]

private theorem increasing1686 : MostafaCompact.increasing (vertices1686.toList.map (vertexKey code1686)) = true := Eq.refl true

private theorem verticesChecked1686 : (letI := codeOrder code1686; vertexVector code1686.Vertex) = vertices1686 :=
  vertexVector_of_increasing code1686 vertices1686 increasing1686

private theorem edgesChecked1686 : ((orderedEdges code1686) == edges1686) = true := Eq.refl true

private theorem adjRaw1686 : ((predecessorsFrom code1686 vertices1686 edges1686).toList == adj1686.toList) = true := Eq.refl true

private theorem adjChecked1686 : (letI := codeOrder code1686; indexedPredecessors code1686.graph) = adj1686 := by
  rw [← predecessorsFrom_eq, verticesChecked1686, beq_iff_eq.mp edgesChecked1686]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1686)

private theorem serial1686 : serialCode code1686 = [19, 288, 304, 561, 567] := Eq.refl [19, 288, 304, 561, 567]

private theorem decoded1686 : decodeKey 4 [19, 288, 304, 561, 567] = some code1686 := by
  rw [← serial1686]
  exact decodeKey_serial code1686 (by decide) (by decide +kernel)

private def code1687 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 2, 6].get⟩

private def adj1687 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 9], [2, 8, 14], [2, 3], [4, 8], [5, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1687 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 1), (3, 1), (5, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1687 : Vector Nat 15 := #v[0, 26, 92, 48, 58, 58, 66, 7, 7, 36, 24, 13, 13, 24, 36]

private theorem bfs1687 : bfsCheck 15 (adjData adj1687) (witnessData witness1687) = true := Eq.refl true

private theorem scores1687 : scoresCheck 15 2 (witnessData witness1687) scaled1687.toList = true := Eq.refl true

private theorem margin1687 : marginCheck 15 (adjData adj1687) scaled1687.toList = true := Eq.refl true

private def vertices1687 : Vector code1687.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1687.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1687.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1687.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1687.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1687.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1687.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1687.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1687.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1687.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1687.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1687.extra 4))⟩]

private def edges1687 : List (code1687.Vertex × code1687.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1687.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1687.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1687.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1687.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1687.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1687.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1687.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1687.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1687.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1687.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1687.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1687.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1687.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1687.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1687.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1687.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1687.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1687.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1687.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1687.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1687.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1687.extra 4))⟩, Sum.inl 3)]

private theorem increasing1687 : MostafaCompact.increasing (vertices1687.toList.map (vertexKey code1687)) = true := Eq.refl true

private theorem verticesChecked1687 : (letI := codeOrder code1687; vertexVector code1687.Vertex) = vertices1687 :=
  vertexVector_of_increasing code1687 vertices1687 increasing1687

private theorem edgesChecked1687 : ((orderedEdges code1687) == edges1687) = true := Eq.refl true

private theorem adjRaw1687 : ((predecessorsFrom code1687 vertices1687 edges1687).toList == adj1687.toList) = true := Eq.refl true

private theorem adjChecked1687 : (letI := codeOrder code1687; indexedPredecessors code1687.graph) = adj1687 := by
  rw [← predecessorsFrom_eq, verticesChecked1687, beq_iff_eq.mp edgesChecked1687]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1687)

private theorem serial1687 : serialCode code1687 = [19, 288, 304, 562, 566] := Eq.refl [19, 288, 304, 562, 566]

private theorem decoded1687 : decodeKey 4 [19, 288, 304, 562, 566] = some code1687 := by
  rw [← serial1687]
  exact decodeKey_serial code1687 (by decide) (by decide +kernel)

private def code1688 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 3, 5].get⟩

private def adj1688 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 10], [2, 9, 14], [2, 3], [4, 8], [7, 9], [5, 8], [4, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1688 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 2), (4, 1), (3, 1), (4, 1), (5, 3), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (3, 1), (5, 2), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (2, 1), (4, 1), (5, 3), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1688 : Vector Nat 15 := #v[0, 78, 283, 144, 185, 185, 198, 44, 22, 44, 90, 50, 31, 50, 90]

private theorem bfs1688 : bfsCheck 15 (adjData adj1688) (witnessData witness1688) = true := Eq.refl true

private theorem scores1688 : scoresCheck 15 6 (witnessData witness1688) scaled1688.toList = true := Eq.refl true

private theorem margin1688 : marginCheck 15 (adjData adj1688) scaled1688.toList = true := Eq.refl true

private def vertices1688 : Vector code1688.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1688.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1688.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1688.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1688.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1688.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1688.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1688.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1688.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1688.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1688.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1688.extra 4))⟩]

private def edges1688 : List (code1688.Vertex × code1688.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1688.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1688.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1688.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1688.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1688.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1688.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1688.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1688.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1688.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1688.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1688.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1688.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1688.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1688.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1688.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1688.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1688.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1688.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1688.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1688.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1688.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1688.extra 4))⟩, Sum.inl 3)]

private theorem increasing1688 : MostafaCompact.increasing (vertices1688.toList.map (vertexKey code1688)) = true := Eq.refl true

private theorem verticesChecked1688 : (letI := codeOrder code1688; vertexVector code1688.Vertex) = vertices1688 :=
  vertexVector_of_increasing code1688 vertices1688 increasing1688

private theorem edgesChecked1688 : ((orderedEdges code1688) == edges1688) = true := Eq.refl true

private theorem adjRaw1688 : ((predecessorsFrom code1688 vertices1688 edges1688).toList == adj1688.toList) = true := Eq.refl true

private theorem adjChecked1688 : (letI := codeOrder code1688; indexedPredecessors code1688.graph) = adj1688 := by
  rw [← predecessorsFrom_eq, verticesChecked1688, beq_iff_eq.mp edgesChecked1688]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1688)

private theorem serial1688 : serialCode code1688 = [19, 288, 304, 563, 565] := Eq.refl [19, 288, 304, 563, 565]

private theorem decoded1688 : decodeKey 4 [19, 288, 304, 563, 565] = some code1688 := by
  rw [← serial1688]
  exact decodeKey_serial code1688 (by decide) (by decide +kernel)

private def code1689 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 4, 4].get⟩

private def adj1689 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 11], [2, 10, 14], [2, 3], [4, 8], [7, 9], [8, 10], [5, 9], [4, 12], [11, 13], [12, 14], [5, 13]]

private def witness1689 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1689 : Vector Nat 15 := #v[0, 26, 94, 48, 62, 62, 66, 22, 9, 9, 22, 22, 9, 9, 22]

private theorem bfs1689 : bfsCheck 15 (adjData adj1689) (witnessData witness1689) = true := Eq.refl true

private theorem scores1689 : scoresCheck 15 2 (witnessData witness1689) scaled1689.toList = true := Eq.refl true

private theorem margin1689 : marginCheck 15 (adjData adj1689) scaled1689.toList = true := Eq.refl true

private def vertices1689 : Vector code1689.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1689.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1689.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1689.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1689.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1689.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1689.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1689.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1689.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1689.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1689.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1689.extra 4))⟩]

private def edges1689 : List (code1689.Vertex × code1689.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1689.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1689.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1689.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1689.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1689.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1689.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1689.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1689.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1689.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1689.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1689.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1689.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1689.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1689.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1689.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1689.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1689.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1689.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1689.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1689.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1689.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1689.extra 4))⟩, Sum.inl 3)]

private theorem increasing1689 : MostafaCompact.increasing (vertices1689.toList.map (vertexKey code1689)) = true := Eq.refl true

private theorem verticesChecked1689 : (letI := codeOrder code1689; vertexVector code1689.Vertex) = vertices1689 :=
  vertexVector_of_increasing code1689 vertices1689 increasing1689

private theorem edgesChecked1689 : ((orderedEdges code1689) == edges1689) = true := Eq.refl true

private theorem adjRaw1689 : ((predecessorsFrom code1689 vertices1689 edges1689).toList == adj1689.toList) = true := Eq.refl true

private theorem adjChecked1689 : (letI := codeOrder code1689; indexedPredecessors code1689.graph) = adj1689 := by
  rw [← predecessorsFrom_eq, verticesChecked1689, beq_iff_eq.mp edgesChecked1689]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1689)

private theorem serial1689 : serialCode code1689 = [19, 288, 304, 564, 564] := Eq.refl [19, 288, 304, 564, 564]

private theorem decoded1689 : decodeKey 4 [19, 288, 304, 564, 564] = some code1689 := by
  rw [← serial1689]
  exact decodeKey_serial code1689 (by decide) (by decide +kernel)

private def code1690 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 0, 7].get⟩

private def adj1690 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 7, 14], [2, 3], [2, 5], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1690 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (9, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (0, 1), (3, 2), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(9, 1), (8, 1), (5, 1), (7, 1), (4, 1), (4, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 1), (3, 1), (6, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (3, 1), (2, 1), (5, 2), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1690 : Vector Nat 15 := #v[0, 26, 84, 48, 78, 54, 66, 20, 46, 34, 22, 12, 14, 26, 38]

private theorem bfs1690 : bfsCheck 15 (adjData adj1690) (witnessData witness1690) = true := Eq.refl true

private theorem scores1690 : scoresCheck 15 2 (witnessData witness1690) scaled1690.toList = true := Eq.refl true

private theorem margin1690 : marginCheck 15 (adjData adj1690) scaled1690.toList = true := Eq.refl true

private def vertices1690 : Vector code1690.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1690.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1690.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1690.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1690.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1690.extra 4))⟩]

private def edges1690 : List (code1690.Vertex × code1690.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1690.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1690.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1690.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1690.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1690.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1690.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1690.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1690.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1690.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1690.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1690.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1690.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1690.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1690.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1690.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1690.extra 4))⟩, Sum.inl 3)]

private theorem increasing1690 : MostafaCompact.increasing (vertices1690.toList.map (vertexKey code1690)) = true := Eq.refl true

private theorem verticesChecked1690 : (letI := codeOrder code1690; vertexVector code1690.Vertex) = vertices1690 :=
  vertexVector_of_increasing code1690 vertices1690 increasing1690

private theorem edgesChecked1690 : ((orderedEdges code1690) == edges1690) = true := Eq.refl true

private theorem adjRaw1690 : ((predecessorsFrom code1690 vertices1690 edges1690).toList == adj1690.toList) = true := Eq.refl true

private theorem adjChecked1690 : (letI := codeOrder code1690; indexedPredecessors code1690.graph) = adj1690 := by
  rw [← predecessorsFrom_eq, verticesChecked1690, beq_iff_eq.mp edgesChecked1690]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1690)

private theorem serial1690 : serialCode code1690 = [19, 288, 305, 560, 567] := Eq.refl [19, 288, 305, 560, 567]

private theorem decoded1690 : decodeKey 4 [19, 288, 305, 560, 567] = some code1690 := by
  rw [← serial1690]
  exact decodeKey_serial code1690 (by decide) (by decide +kernel)

private def code1691 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 1, 6].get⟩

private def adj1691 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [7, 8, 14], [2, 3], [2, 5], [4, 5], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1691 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (5, 2), (7, 2), (4, 1), (3, 1), (6, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (4, 1), (6, 1), (4, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1691 : Vector Nat 15 := #v[0, 26, 87, 48, 62, 46, 66, 35, 12, 40, 28, 17, 13, 20, 32]

private theorem bfs1691 : bfsCheck 15 (adjData adj1691) (witnessData witness1691) = true := Eq.refl true

private theorem scores1691 : scoresCheck 15 2 (witnessData witness1691) scaled1691.toList = true := Eq.refl true

private theorem margin1691 : marginCheck 15 (adjData adj1691) scaled1691.toList = true := Eq.refl true

private def vertices1691 : Vector code1691.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1691.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1691.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1691.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1691.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1691.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1691.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1691.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1691.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1691.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1691.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1691.extra 4))⟩]

private def edges1691 : List (code1691.Vertex × code1691.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1691.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1691.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1691.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1691.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1691.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1691.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1691.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1691.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1691.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1691.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1691.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1691.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1691.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1691.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1691.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1691.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1691.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1691.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1691.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1691.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1691.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1691.extra 4))⟩, Sum.inl 3)]

private theorem increasing1691 : MostafaCompact.increasing (vertices1691.toList.map (vertexKey code1691)) = true := Eq.refl true

private theorem verticesChecked1691 : (letI := codeOrder code1691; vertexVector code1691.Vertex) = vertices1691 :=
  vertexVector_of_increasing code1691 vertices1691 increasing1691

private theorem edgesChecked1691 : ((orderedEdges code1691) == edges1691) = true := Eq.refl true

private theorem adjRaw1691 : ((predecessorsFrom code1691 vertices1691 edges1691).toList == adj1691.toList) = true := Eq.refl true

private theorem adjChecked1691 : (letI := codeOrder code1691; indexedPredecessors code1691.graph) = adj1691 := by
  rw [← predecessorsFrom_eq, verticesChecked1691, beq_iff_eq.mp edgesChecked1691]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1691)

private theorem serial1691 : serialCode code1691 = [19, 288, 305, 561, 566] := Eq.refl [19, 288, 305, 561, 566]

private theorem decoded1691 : decodeKey 4 [19, 288, 305, 561, 566] = some code1691 := by
  rw [← serial1691]
  exact decodeKey_serial code1691 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1680).take 12 = [[18, 290, 309, 561, 561], [18, 291, 307, 560, 563], [18, 291, 307, 561, 562], [18, 291, 308, 560, 562], [18, 291, 308, 561, 561], [19, 288, 304, 560, 568], [19, 288, 304, 561, 567], [19, 288, 304, 562, 566], [19, 288, 304, 563, 565], [19, 288, 304, 564, 564], [19, 288, 305, 560, 567], [19, 288, 305, 561, 566]] :=
  Eq.refl [[18, 290, 309, 561, 561], [18, 291, 307, 560, 563], [18, 291, 307, 561, 562], [18, 291, 308, 560, 562], [18, 291, 308, 561, 561], [19, 288, 304, 560, 568], [19, 288, 304, 561, 567], [19, 288, 304, 562, 566], [19, 288, 304, 563, 565], [19, 288, 304, 564, 564], [19, 288, 305, 560, 567], [19, 288, 305, 561, 566]]

theorem slice1680 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1680 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1680 (MostafaFinal.strict_of_compact code1680 adj1680 witness1680
    scaled1680 2 adjChecked1680.symm bfs1680 scores1680 margin1680)
  (scoresOn_cons decoded1681 (MostafaFinal.strict_of_compact code1681 adj1681 witness1681
    scaled1681 2 adjChecked1681.symm bfs1681 scores1681 margin1681)
  (scoresOn_cons decoded1682 (MostafaFinal.strict_of_compact code1682 adj1682 witness1682
    scaled1682 2 adjChecked1682.symm bfs1682 scores1682 margin1682)
  (scoresOn_cons decoded1683 (MostafaFinal.strict_of_compact code1683 adj1683 witness1683
    scaled1683 6 adjChecked1683.symm bfs1683 scores1683 margin1683)
  (scoresOn_cons decoded1684 (MostafaFinal.strict_of_compact code1684 adj1684 witness1684
    scaled1684 2 adjChecked1684.symm bfs1684 scores1684 margin1684)
  (scoresOn_cons decoded1685 (MostafaFinal.strict_of_compact code1685 adj1685 witness1685
    scaled1685 2 adjChecked1685.symm bfs1685 scores1685 margin1685)
  (scoresOn_cons decoded1686 (MostafaFinal.strict_of_compact code1686 adj1686 witness1686
    scaled1686 6 adjChecked1686.symm bfs1686 scores1686 margin1686)
  (scoresOn_cons decoded1687 (MostafaFinal.strict_of_compact code1687 adj1687 witness1687
    scaled1687 2 adjChecked1687.symm bfs1687 scores1687 margin1687)
  (scoresOn_cons decoded1688 (MostafaFinal.strict_of_compact code1688 adj1688 witness1688
    scaled1688 6 adjChecked1688.symm bfs1688 scores1688 margin1688)
  (scoresOn_cons decoded1689 (MostafaFinal.strict_of_compact code1689 adj1689 witness1689
    scaled1689 2 adjChecked1689.symm bfs1689 scores1689 margin1689)
  (scoresOn_cons decoded1690 (MostafaFinal.strict_of_compact code1690 adj1690 witness1690
    scaled1690 2 adjChecked1690.symm bfs1690 scores1690 margin1690)
  (scoresOn_cons decoded1691 (MostafaFinal.strict_of_compact code1691 adj1691 witness1691
    scaled1691 2 adjChecked1691.symm bfs1691 scores1691 margin1691)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1680N12
