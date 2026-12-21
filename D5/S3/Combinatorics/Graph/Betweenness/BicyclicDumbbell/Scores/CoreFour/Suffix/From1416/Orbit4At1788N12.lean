/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1788N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1788 through 1799. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1788N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1788 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 2, 3].get⟩

private def adj1788 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 14], [1, 6], [2, 8, 11], [2, 9, 13], [3, 7], [6, 10], [4, 9], [5, 8], [7, 14], [4, 12], [11, 13], [5, 12], [2, 10]]

private def witness1788 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (9, 1), (9, 1), (5, 1), (9, 1), (10, 2), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (8, 1), (8, 1), (4, 1), (8, 1), (9, 2), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (7, 1), (7, 1), (3, 1), (7, 1), (8, 2), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 1), (5, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (6, 1), (6, 1), (2, 1), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (5, 1), (5, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (1, 1), (6, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (0, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (3, 2), (6, 1), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 1), (2, 1), (7, 2), (6, 2), (3, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (4, 2)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (3, 2), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1), (0, 1)]]

private def scaled1788 : Vector Nat 15 := #v[0, 26, 102, 48, 47, 47, 66, 80, 4, 4, 90, 13, 4, 13, 96]

private theorem bfs1788 : bfsCheck 15 (adjData adj1788) (witnessData witness1788) = true := Eq.refl true

private theorem scores1788 : scoresCheck 15 2 (witnessData witness1788) scaled1788.toList = true := Eq.refl true

private theorem margin1788 : marginCheck 15 (adjData adj1788) scaled1788.toList = true := Eq.refl true

private def vertices1788 : Vector code1788.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1788.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1788.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1788.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1788.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1788.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1788.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1788.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1788.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1788.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1788.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1788.extra 0))⟩]

private def edges1788 : List (code1788.Vertex × code1788.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1788.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1788.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1788.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1788.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1788.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1788.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1788.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1788.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1788.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1788.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1788.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1788.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1788.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1788.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1788.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1788.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1788.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1788.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1788.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1788.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1788.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1788.extra 4))⟩, Sum.inl 3)]

private theorem increasing1788 : MostafaCompact.increasing (vertices1788.toList.map (vertexKey code1788)) = true := Eq.refl true

private theorem verticesChecked1788 : (letI := codeOrder code1788; vertexVector code1788.Vertex) = vertices1788 :=
  vertexVector_of_increasing code1788 vertices1788 increasing1788

private theorem edgesChecked1788 : ((orderedEdges code1788) == edges1788) = true := Eq.refl true

private theorem adjRaw1788 : ((predecessorsFrom code1788 vertices1788 edges1788).toList == adj1788.toList) = true := Eq.refl true

private theorem adjChecked1788 : (letI := codeOrder code1788; indexedPredecessors code1788.graph) = adj1788 := by
  rw [← predecessorsFrom_eq, verticesChecked1788, beq_iff_eq.mp edgesChecked1788]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1788)

private theorem serial1788 : serialCode code1788 = [22, 288, 304, 562, 563] := Eq.refl [22, 288, 304, 562, 563]

private theorem decoded1788 : decodeKey 4 [22, 288, 304, 562, 563] = some code1788 := by
  rw [← serial1788]
  exact decodeKey_serial code1788 (by decide) (by decide +kernel)

private def code1789 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 1, 0, 4].get⟩

private def adj1789 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 5, 10], [4, 7, 13], [3, 8], [2, 5], [6, 9], [8, 14], [4, 11], [10, 12], [11, 13], [5, 12], [2, 9]]

private def witness1789 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 2), (3, 1), (8, 1), (4, 1), (5, 1), (9, 1), (10, 1), (11, 3), (10, 2), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 2), (2, 1), (7, 1), (3, 1), (4, 1), (8, 1), (9, 1), (10, 3), (9, 2), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 2), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 3), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 2), (1, 1), (6, 1), (2, 1), (3, 1), (7, 1), (8, 1), (9, 3), (8, 2), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (2, 2), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (2, 1), (3, 2), (2, 1), (1, 1), (3, 2)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (0, 1), (5, 1), (1, 1), (2, 1), (6, 1), (7, 1), (8, 3), (7, 2), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 2), (1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (3, 2), (4, 3), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (1, 1), (4, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 3), (6, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 3), (5, 2), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (3, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (3, 2), (7, 1), (4, 3), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(11, 3), (10, 3), (4, 3), (9, 3), (3, 2), (2, 1), (8, 3), (3, 1), (7, 3), (6, 3), (2, 1), (1, 1), (0, 1), (1, 1), (5, 3)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 1), (1, 1), (7, 2), (2, 1), (6, 2), (5, 2), (3, 2), (2, 1), (1, 1), (0, 1), (4, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 3), (4, 2), (0, 1)]]

private def scaled1789 : Vector Nat 15 := #v[0, 78, 302, 144, 198, 114, 198, 64, 240, 270, 80, 28, 14, 52, 288]

private theorem bfs1789 : bfsCheck 15 (adjData adj1789) (witnessData witness1789) = true := Eq.refl true

private theorem scores1789 : scoresCheck 15 6 (witnessData witness1789) scaled1789.toList = true := Eq.refl true

private theorem margin1789 : marginCheck 15 (adjData adj1789) scaled1789.toList = true := Eq.refl true

private def vertices1789 : Vector code1789.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1789.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1789.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1789.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1789.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1789.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1789.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1789.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1789.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1789.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1789.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1789.extra 0))⟩]

private def edges1789 : List (code1789.Vertex × code1789.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1789.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1789.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1789.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1789.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1789.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1789.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1789.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1789.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1789.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1789.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1789.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1789.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1789.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1789.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1789.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1789.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1789.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1789.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1789.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1789.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1789.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1789.extra 4))⟩, Sum.inl 3)]

private theorem increasing1789 : MostafaCompact.increasing (vertices1789.toList.map (vertexKey code1789)) = true := Eq.refl true

private theorem verticesChecked1789 : (letI := codeOrder code1789; vertexVector code1789.Vertex) = vertices1789 :=
  vertexVector_of_increasing code1789 vertices1789 increasing1789

private theorem edgesChecked1789 : ((orderedEdges code1789) == edges1789) = true := Eq.refl true

private theorem adjRaw1789 : ((predecessorsFrom code1789 vertices1789 edges1789).toList == adj1789.toList) = true := Eq.refl true

private theorem adjChecked1789 : (letI := codeOrder code1789; indexedPredecessors code1789.graph) = adj1789 := by
  rw [← predecessorsFrom_eq, verticesChecked1789, beq_iff_eq.mp edgesChecked1789]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1789)

private theorem serial1789 : serialCode code1789 = [22, 288, 305, 560, 564] := Eq.refl [22, 288, 305, 560, 564]

private theorem decoded1789 : decodeKey 4 [22, 288, 305, 560, 564] = some code1789 := by
  rw [← serial1789]
  exact decodeKey_serial code1789 (by decide) (by decide +kernel)

private def code1790 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 1, 1, 3].get⟩

private def adj1790 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 9, 11], [7, 9, 13], [3, 8], [2, 5], [6, 10], [4, 5], [8, 14], [4, 12], [11, 13], [5, 12], [2, 10]]

private def witness1790 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 1), (3, 1), (8, 1), (4, 1), (9, 1), (5, 1), (9, 1), (10, 1), (10, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 1), (2, 1), (7, 1), (3, 1), (8, 1), (4, 1), (8, 1), (9, 1), (9, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 1), (1, 1), (6, 1), (2, 1), (7, 1), (3, 1), (7, 1), (8, 1), (8, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (0, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (0, 1), (5, 1), (1, 1), (6, 1), (2, 1), (6, 1), (7, 1), (7, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (1, 1), (4, 1), (0, 1), (5, 1), (1, 1), (5, 1), (6, 1), (6, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (1, 1), (6, 1), (2, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (0, 1), (4, 1), (5, 1), (5, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (3, 2), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (2, 1), (7, 1), (3, 1), (6, 1), (3, 2), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (3, 2), (1, 1), (7, 1), (2, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (4, 1), (0, 1)]]

private def scaled1790 : Vector Nat 15 := #v[0, 26, 102, 48, 54, 26, 66, 32, 80, 4, 90, 20, 4, 6, 96]

private theorem bfs1790 : bfsCheck 15 (adjData adj1790) (witnessData witness1790) = true := Eq.refl true

private theorem scores1790 : scoresCheck 15 2 (witnessData witness1790) scaled1790.toList = true := Eq.refl true

private theorem margin1790 : marginCheck 15 (adjData adj1790) scaled1790.toList = true := Eq.refl true

private def vertices1790 : Vector code1790.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1790.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1790.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1790.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1790.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1790.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1790.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1790.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1790.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1790.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1790.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1790.extra 0))⟩]

private def edges1790 : List (code1790.Vertex × code1790.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1790.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1790.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1790.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1790.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1790.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1790.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1790.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1790.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1790.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1790.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1790.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1790.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1790.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1790.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1790.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1790.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1790.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1790.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1790.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1790.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1790.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1790.extra 4))⟩, Sum.inl 3)]

private theorem increasing1790 : MostafaCompact.increasing (vertices1790.toList.map (vertexKey code1790)) = true := Eq.refl true

private theorem verticesChecked1790 : (letI := codeOrder code1790; vertexVector code1790.Vertex) = vertices1790 :=
  vertexVector_of_increasing code1790 vertices1790 increasing1790

private theorem edgesChecked1790 : ((orderedEdges code1790) == edges1790) = true := Eq.refl true

private theorem adjRaw1790 : ((predecessorsFrom code1790 vertices1790 edges1790).toList == adj1790.toList) = true := Eq.refl true

private theorem adjChecked1790 : (letI := codeOrder code1790; indexedPredecessors code1790.graph) = adj1790 := by
  rw [← predecessorsFrom_eq, verticesChecked1790, beq_iff_eq.mp edgesChecked1790]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1790)

private theorem serial1790 : serialCode code1790 = [22, 288, 305, 561, 563] := Eq.refl [22, 288, 305, 561, 563]

private theorem decoded1790 : decodeKey 4 [22, 288, 305, 561, 563] = some code1790 := by
  rw [← serial1790]
  exact decodeKey_serial code1790 (by decide) (by decide +kernel)

private def code1791 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 1, 2, 2].get⟩

private def adj1791 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 9, 12], [7, 10, 13], [3, 8], [2, 5], [6, 11], [4, 10], [5, 9], [8, 14], [4, 13], [5, 12], [2, 11]]

private def witness1791 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 1), (3, 1), (8, 1), (4, 1), (9, 1), (10, 2), (5, 1), (9, 1), (10, 2), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 1), (2, 1), (7, 1), (3, 1), (8, 1), (9, 2), (4, 1), (8, 1), (9, 2), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 2), (3, 1), (7, 1), (8, 2), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (3, 3), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (3, 3), (0, 1), (6, 1), (1, 1), (5, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 2), (2, 1), (6, 1), (7, 2), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (3, 2), (2, 1), (3, 1), (3, 2), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 2), (1, 1), (5, 1), (6, 2), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (3, 2), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 1), (1, 1), (7, 2), (2, 1), (6, 2), (1, 1), (0, 1), (5, 2), (3, 2), (2, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (0, 1), (4, 1), (5, 2), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (3, 2), (5, 1), (2, 1), (3, 2), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 1), (1, 1), (7, 2), (2, 1), (6, 2), (3, 2), (2, 1), (5, 2), (1, 1), (0, 1), (4, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 2), (0, 1)]]

private def scaled1791 : Vector Nat 15 := #v[0, 78, 308, 144, 162, 78, 198, 98, 240, 35, 14, 270, 35, 14, 288]

private theorem bfs1791 : bfsCheck 15 (adjData adj1791) (witnessData witness1791) = true := Eq.refl true

private theorem scores1791 : scoresCheck 15 6 (witnessData witness1791) scaled1791.toList = true := Eq.refl true

private theorem margin1791 : marginCheck 15 (adjData adj1791) scaled1791.toList = true := Eq.refl true

private def vertices1791 : Vector code1791.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1791.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1791.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1791.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1791.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1791.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1791.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1791.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1791.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1791.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1791.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1791.extra 0))⟩]

private def edges1791 : List (code1791.Vertex × code1791.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1791.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1791.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1791.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1791.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1791.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1791.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1791.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1791.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1791.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1791.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1791.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1791.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1791.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1791.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1791.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1791.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1791.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1791.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1791.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1791.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1791.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1791.extra 4))⟩, Sum.inl 3)]

private theorem increasing1791 : MostafaCompact.increasing (vertices1791.toList.map (vertexKey code1791)) = true := Eq.refl true

private theorem verticesChecked1791 : (letI := codeOrder code1791; vertexVector code1791.Vertex) = vertices1791 :=
  vertexVector_of_increasing code1791 vertices1791 increasing1791

private theorem edgesChecked1791 : ((orderedEdges code1791) == edges1791) = true := Eq.refl true

private theorem adjRaw1791 : ((predecessorsFrom code1791 vertices1791 edges1791).toList == adj1791.toList) = true := Eq.refl true

private theorem adjChecked1791 : (letI := codeOrder code1791; indexedPredecessors code1791.graph) = adj1791 := by
  rw [← predecessorsFrom_eq, verticesChecked1791, beq_iff_eq.mp edgesChecked1791]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1791)

private theorem serial1791 : serialCode code1791 = [22, 288, 305, 562, 562] := Eq.refl [22, 288, 305, 562, 562]

private theorem decoded1791 : decodeKey 4 [22, 288, 305, 562, 562] = some code1791 := by
  rw [← serial1791]
  exact decodeKey_serial code1791 (by decide) (by decide +kernel)

private def code1792 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 2, 0, 3].get⟩

private def adj1792 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 5, 11], [4, 8, 13], [3, 9], [2, 8], [5, 7], [6, 10], [9, 14], [4, 12], [11, 13], [5, 12], [2, 10]]

private def witness1792 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 1), (3, 1), (8, 1), (9, 1), (4, 1), (5, 1), (9, 1), (10, 1), (10, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 1), (2, 1), (7, 1), (8, 1), (3, 1), (4, 1), (8, 1), (9, 1), (9, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 1), (1, 1), (6, 1), (7, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (0, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (0, 1), (5, 1), (6, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (3, 1), (3, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (2, 1), (7, 1), (4, 2), (3, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (1, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (0, 1)]]

private def scaled1792 : Vector Nat 15 := #v[0, 26, 103, 48, 71, 29, 66, 16, 5, 80, 90, 19, 2, 5, 96]

private theorem bfs1792 : bfsCheck 15 (adjData adj1792) (witnessData witness1792) = true := Eq.refl true

private theorem scores1792 : scoresCheck 15 2 (witnessData witness1792) scaled1792.toList = true := Eq.refl true

private theorem margin1792 : marginCheck 15 (adjData adj1792) scaled1792.toList = true := Eq.refl true

private def vertices1792 : Vector code1792.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1792.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1792.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1792.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1792.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1792.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1792.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1792.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1792.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1792.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1792.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1792.extra 0))⟩]

private def edges1792 : List (code1792.Vertex × code1792.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1792.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1792.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1792.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1792.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1792.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1792.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1792.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1792.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1792.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1792.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1792.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1792.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1792.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1792.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1792.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1792.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1792.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1792.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1792.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1792.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1792.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1792.extra 4))⟩, Sum.inl 3)]

private theorem increasing1792 : MostafaCompact.increasing (vertices1792.toList.map (vertexKey code1792)) = true := Eq.refl true

private theorem verticesChecked1792 : (letI := codeOrder code1792; vertexVector code1792.Vertex) = vertices1792 :=
  vertexVector_of_increasing code1792 vertices1792 increasing1792

private theorem edgesChecked1792 : ((orderedEdges code1792) == edges1792) = true := Eq.refl true

private theorem adjRaw1792 : ((predecessorsFrom code1792 vertices1792 edges1792).toList == adj1792.toList) = true := Eq.refl true

private theorem adjChecked1792 : (letI := codeOrder code1792; indexedPredecessors code1792.graph) = adj1792 := by
  rw [← predecessorsFrom_eq, verticesChecked1792, beq_iff_eq.mp edgesChecked1792]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1792)

private theorem serial1792 : serialCode code1792 = [22, 288, 306, 560, 563] := Eq.refl [22, 288, 306, 560, 563]

private theorem decoded1792 : decodeKey 4 [22, 288, 306, 560, 563] = some code1792 := by
  rw [← serial1792]
  exact decodeKey_serial code1792 (by decide) (by decide +kernel)

private def code1793 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 2, 1, 2].get⟩

private def adj1793 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 10, 12], [8, 10, 13], [3, 9], [2, 8], [5, 7], [6, 11], [4, 5], [9, 14], [4, 13], [5, 12], [2, 11]]

private def witness1793 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (10, 2), (3, 1), (8, 1), (9, 1), (4, 1), (9, 1), (5, 1), (9, 1), (10, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (9, 2), (2, 1), (7, 1), (8, 1), (3, 1), (8, 1), (4, 1), (8, 1), (9, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (3, 2), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (8, 2), (1, 1), (6, 1), (7, 1), (2, 1), (7, 1), (3, 1), (7, 1), (8, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 2), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 1), (0, 1), (7, 2), (2, 1), (1, 1), (6, 2), (1, 1), (5, 2), (2, 1), (1, 1), (4, 2)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (7, 2), (0, 1), (5, 1), (6, 1), (1, 1), (6, 1), (2, 1), (6, 1), (7, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 2), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (3, 2), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (0, 1), (5, 1), (1, 1), (5, 1), (6, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (1, 1), (6, 1), (3, 2), (2, 1), (5, 1), (0, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (2, 1), (3, 1), (4, 1), (1, 1), (4, 1), (0, 1), (4, 1), (5, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (6, 1), (3, 1), (3, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (1, 1), (7, 1), (3, 1), (2, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (0, 1)]]

private def scaled1793 : Vector Nat 15 := #v[0, 26, 104, 48, 61, 12, 66, 25, 13, 80, 11, 90, 18, 4, 96]

private theorem bfs1793 : bfsCheck 15 (adjData adj1793) (witnessData witness1793) = true := Eq.refl true

private theorem scores1793 : scoresCheck 15 2 (witnessData witness1793) scaled1793.toList = true := Eq.refl true

private theorem margin1793 : marginCheck 15 (adjData adj1793) scaled1793.toList = true := Eq.refl true

private def vertices1793 : Vector code1793.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1793.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1793.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1793.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1793.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1793.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1793.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1793.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1793.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1793.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1793.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1793.extra 0))⟩]

private def edges1793 : List (code1793.Vertex × code1793.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1793.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1793.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1793.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1793.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1793.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1793.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1793.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1793.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1793.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1793.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1793.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1793.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1793.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1793.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1793.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1793.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1793.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1793.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1793.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1793.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1793.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1793.extra 4))⟩, Sum.inl 3)]

private theorem increasing1793 : MostafaCompact.increasing (vertices1793.toList.map (vertexKey code1793)) = true := Eq.refl true

private theorem verticesChecked1793 : (letI := codeOrder code1793; vertexVector code1793.Vertex) = vertices1793 :=
  vertexVector_of_increasing code1793 vertices1793 increasing1793

private theorem edgesChecked1793 : ((orderedEdges code1793) == edges1793) = true := Eq.refl true

private theorem adjRaw1793 : ((predecessorsFrom code1793 vertices1793 edges1793).toList == adj1793.toList) = true := Eq.refl true

private theorem adjChecked1793 : (letI := codeOrder code1793; indexedPredecessors code1793.graph) = adj1793 := by
  rw [← predecessorsFrom_eq, verticesChecked1793, beq_iff_eq.mp edgesChecked1793]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1793)

private theorem serial1793 : serialCode code1793 = [22, 288, 306, 561, 562] := Eq.refl [22, 288, 306, 561, 562]

private theorem decoded1793 : decodeKey 4 [22, 288, 306, 561, 562] = some code1793 := by
  rw [← serial1793]
  exact decodeKey_serial code1793 (by decide) (by decide +kernel)

private def code1794 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 3, 0, 2].get⟩

private def adj1794 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 5, 12], [4, 9, 13], [3, 10], [2, 8], [7, 9], [5, 8], [6, 11], [10, 14], [4, 13], [5, 12], [2, 11]]

private def witness1794 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 1), (3, 1), (8, 1), (9, 1), (10, 2), (4, 1), (5, 1), (9, 1), (10, 2), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 1), (2, 1), (7, 1), (8, 1), (9, 2), (3, 1), (4, 1), (8, 1), (9, 2), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 1), (1, 1), (6, 1), (7, 1), (8, 2), (2, 1), (3, 1), (7, 1), (8, 2), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (2, 1), (3, 2), (2, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (0, 1), (6, 1), (3, 2), (2, 1), (1, 1), (5, 1), (4, 1), (2, 2), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 1), (0, 1), (5, 1), (6, 1), (7, 2), (1, 1), (2, 1), (6, 1), (7, 2), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (3, 2), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 3), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (3, 2), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1), (4, 3), (3, 1), (3, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 1), (1, 1), (7, 2), (2, 1), (1, 1), (0, 1), (6, 2), (5, 2), (3, 2), (2, 1), (4, 2)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (6, 2), (0, 1), (1, 1), (5, 1), (6, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (4, 1), (5, 2), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 2), (6, 1), (3, 1), (4, 3), (3, 2), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 2), (1, 1), (7, 2), (4, 3), (3, 1), (2, 1), (6, 2), (5, 2), (1, 1), (0, 1), (4, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (1, 1), (3, 1), (4, 2), (0, 1)]]

private def scaled1794 : Vector Nat 15 := #v[0, 78, 318, 144, 191, 86, 198, 77, 35, 24, 240, 270, 29, 8, 288]

private theorem bfs1794 : bfsCheck 15 (adjData adj1794) (witnessData witness1794) = true := Eq.refl true

private theorem scores1794 : scoresCheck 15 6 (witnessData witness1794) scaled1794.toList = true := Eq.refl true

private theorem margin1794 : marginCheck 15 (adjData adj1794) scaled1794.toList = true := Eq.refl true

private def vertices1794 : Vector code1794.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1794.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1794.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1794.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1794.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1794.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1794.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1794.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1794.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1794.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1794.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1794.extra 0))⟩]

private def edges1794 : List (code1794.Vertex × code1794.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1794.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1794.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1794.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1794.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1794.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1794.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1794.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1794.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1794.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1794.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1794.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1794.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1794.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1794.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1794.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1794.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1794.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1794.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1794.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1794.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1794.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1794.extra 4))⟩, Sum.inl 3)]

private theorem increasing1794 : MostafaCompact.increasing (vertices1794.toList.map (vertexKey code1794)) = true := Eq.refl true

private theorem verticesChecked1794 : (letI := codeOrder code1794; vertexVector code1794.Vertex) = vertices1794 :=
  vertexVector_of_increasing code1794 vertices1794 increasing1794

private theorem edgesChecked1794 : ((orderedEdges code1794) == edges1794) = true := Eq.refl true

private theorem adjRaw1794 : ((predecessorsFrom code1794 vertices1794 edges1794).toList == adj1794.toList) = true := Eq.refl true

private theorem adjChecked1794 : (letI := codeOrder code1794; indexedPredecessors code1794.graph) = adj1794 := by
  rw [← predecessorsFrom_eq, verticesChecked1794, beq_iff_eq.mp edgesChecked1794]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1794)

private theorem serial1794 : serialCode code1794 = [22, 288, 307, 560, 562] := Eq.refl [22, 288, 307, 560, 562]

private theorem decoded1794 : decodeKey 4 [22, 288, 307, 560, 562] = some code1794 := by
  rw [← serial1794]
  exact decodeKey_serial code1794 (by decide) (by decide +kernel)

private def code1795 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 3, 1, 1].get⟩

private def adj1795 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 14], [1, 6], [2, 11, 13], [9, 11, 13], [3, 10], [2, 8], [7, 9], [5, 8], [6, 12], [4, 5], [10, 14], [4, 5], [2, 12]]

private def witness1795 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (10, 2), (3, 1), (8, 1), (9, 1), (10, 1), (4, 1), (9, 1), (5, 1), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (9, 2), (2, 1), (7, 1), (8, 1), (9, 1), (3, 1), (8, 1), (4, 1), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (3, 2), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (8, 2), (1, 1), (6, 1), (7, 1), (8, 1), (2, 1), (7, 1), (3, 1), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 2), (5, 1), (2, 1), (3, 1), (3, 2), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (2, 2), (0, 1), (7, 2), (3, 1), (2, 1), (1, 1), (6, 2), (1, 1), (5, 2), (1, 1), (4, 2)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (7, 2), (0, 1), (5, 1), (6, 1), (7, 1), (1, 1), (6, 1), (2, 1), (6, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (3, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (3, 1), (2, 1), (6, 1), (1, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (3, 2), (1, 1), (7, 1), (2, 1), (1, 1), (0, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (6, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (1, 1), (6, 1), (3, 1), (3, 1), (2, 1), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (1, 1), (6, 1), (3, 1), (3, 1), (2, 1), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1)]]

private def scaled1795 : Vector Nat 15 := #v[0, 26, 106, 48, 53, 11, 66, 34, 20, 8, 80, 10, 90, 10, 96]

private theorem bfs1795 : bfsCheck 15 (adjData adj1795) (witnessData witness1795) = true := Eq.refl true

private theorem scores1795 : scoresCheck 15 2 (witnessData witness1795) scaled1795.toList = true := Eq.refl true

private theorem margin1795 : marginCheck 15 (adjData adj1795) scaled1795.toList = true := Eq.refl true

private def vertices1795 : Vector code1795.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1795.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1795.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1795.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1795.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1795.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1795.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1795.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1795.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1795.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1795.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1795.extra 0))⟩]

private def edges1795 : List (code1795.Vertex × code1795.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1795.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1795.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1795.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1795.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1795.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1795.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1795.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1795.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1795.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1795.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1795.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1795.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1795.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1795.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1795.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1795.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1795.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1795.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1795.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1795.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1795.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1795.extra 4))⟩, Sum.inl 3)]

private theorem increasing1795 : MostafaCompact.increasing (vertices1795.toList.map (vertexKey code1795)) = true := Eq.refl true

private theorem verticesChecked1795 : (letI := codeOrder code1795; vertexVector code1795.Vertex) = vertices1795 :=
  vertexVector_of_increasing code1795 vertices1795 increasing1795

private theorem edgesChecked1795 : ((orderedEdges code1795) == edges1795) = true := Eq.refl true

private theorem adjRaw1795 : ((predecessorsFrom code1795 vertices1795 edges1795).toList == adj1795.toList) = true := Eq.refl true

private theorem adjChecked1795 : (letI := codeOrder code1795; indexedPredecessors code1795.graph) = adj1795 := by
  rw [← predecessorsFrom_eq, verticesChecked1795, beq_iff_eq.mp edgesChecked1795]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1795)

private theorem serial1795 : serialCode code1795 = [22, 288, 307, 561, 561] := Eq.refl [22, 288, 307, 561, 561]

private theorem decoded1795 : decodeKey 4 [22, 288, 307, 561, 561] = some code1795 := by
  rw [← serial1795]
  exact decodeKey_serial code1795 (by decide) (by decide +kernel)

private def code1796 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 1, 1, 0, 3].get⟩

private def adj1796 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 14], [1, 7], [5, 6, 11], [2, 4], [4, 8, 13], [3, 9], [2, 6], [7, 10], [9, 14], [4, 12], [11, 13], [6, 12], [2, 10]]

private def witness1796 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (9, 1), (8, 1), (9, 1), (3, 1), (8, 1), (4, 1), (5, 1), (10, 1), (11, 2), (10, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (8, 1), (7, 1), (8, 1), (2, 1), (7, 1), (3, 1), (4, 1), (9, 1), (10, 2), (9, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (7, 1), (6, 1), (7, 1), (1, 1), (6, 1), (2, 1), (3, 1), (8, 1), (9, 2), (8, 1), (4, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (0, 1), (1, 1), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 1), (0, 1), (6, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 1), (2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (1, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (1, 1), (2, 1), (2, 1), (7, 1), (3, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(11, 2), (10, 2), (4, 2), (9, 2), (2, 1), (3, 1), (2, 1), (8, 2), (3, 1), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1), (5, 2)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (3, 1), (1, 1), (7, 1), (2, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1)]]

private def scaled1796 : Vector Nat 15 := #v[0, 26, 100, 48, 36, 40, 36, 66, 40, 80, 90, 12, 2, 12, 96]

private theorem bfs1796 : bfsCheck 15 (adjData adj1796) (witnessData witness1796) = true := Eq.refl true

private theorem scores1796 : scoresCheck 15 2 (witnessData witness1796) scaled1796.toList = true := Eq.refl true

private theorem margin1796 : marginCheck 15 (adjData adj1796) scaled1796.toList = true := Eq.refl true

private def vertices1796 : Vector code1796.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1796.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1796.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1796.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1796.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1796.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1796.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1796.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1796.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1796.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1796.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1796.extra 0))⟩]

private def edges1796 : List (code1796.Vertex × code1796.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1796.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1796.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1796.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1796.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1796.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1796.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1796.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1796.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1796.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1796.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1796.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1796.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1796.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1796.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1796.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1796.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1796.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1796.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1796.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1796.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1796.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1796.extra 4))⟩, Sum.inl 3)]

private theorem increasing1796 : MostafaCompact.increasing (vertices1796.toList.map (vertexKey code1796)) = true := Eq.refl true

private theorem verticesChecked1796 : (letI := codeOrder code1796; vertexVector code1796.Vertex) = vertices1796 :=
  vertexVector_of_increasing code1796 vertices1796 increasing1796

private theorem edgesChecked1796 : ((orderedEdges code1796) == edges1796) = true := Eq.refl true

private theorem adjRaw1796 : ((predecessorsFrom code1796 vertices1796 edges1796).toList == adj1796.toList) = true := Eq.refl true

private theorem adjChecked1796 : (letI := codeOrder code1796; indexedPredecessors code1796.graph) = adj1796 := by
  rw [← predecessorsFrom_eq, verticesChecked1796, beq_iff_eq.mp edgesChecked1796]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1796)

private theorem serial1796 : serialCode code1796 = [22, 289, 305, 560, 563] := Eq.refl [22, 289, 305, 560, 563]

private theorem decoded1796 : decodeKey 4 [22, 289, 305, 560, 563] = some code1796 := by
  rw [← serial1796]
  exact decodeKey_serial code1796 (by decide) (by decide +kernel)

private def code1797 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 1, 1, 1, 2].get⟩

private def adj1797 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 14], [1, 7], [5, 10, 12], [2, 4], [8, 10, 13], [3, 9], [2, 6], [7, 11], [4, 6], [9, 14], [4, 13], [6, 12], [2, 11]]

private def witness1797 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (9, 1), (8, 1), (9, 1), (3, 1), (8, 1), (4, 1), (10, 2), (5, 1), (10, 1), (10, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (8, 1), (7, 1), (8, 1), (2, 1), (7, 1), (3, 1), (9, 2), (4, 1), (9, 1), (9, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (3, 1), (3, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (7, 1), (6, 1), (7, 1), (1, 1), (6, 1), (2, 1), (8, 2), (3, 1), (8, 1), (8, 1), (4, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (0, 1), (1, 1), (2, 1), (6, 1), (3, 2), (5, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (3, 2), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (3, 2), (0, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (0, 1), (5, 1), (1, 1), (7, 2), (2, 1), (7, 1), (7, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (3, 2), (2, 1), (1, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (0, 1), (6, 2), (1, 1), (6, 1), (6, 1), (2, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (1, 1), (2, 1), (1, 1), (7, 2), (2, 1), (6, 2), (0, 1), (5, 2), (2, 1), (2, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (0, 1), (5, 1), (5, 1), (1, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (1, 1), (2, 1), (2, 1), (7, 1), (3, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 1), (3, 1), (1, 1), (7, 1), (2, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 2), (1, 1), (4, 1), (4, 1), (0, 1)]]

private def scaled1797 : Vector Nat 15 := #v[0, 26, 102, 48, 33, 41, 33, 66, 41, 80, 4, 90, 4, 4, 96]

private theorem bfs1797 : bfsCheck 15 (adjData adj1797) (witnessData witness1797) = true := Eq.refl true

private theorem scores1797 : scoresCheck 15 2 (witnessData witness1797) scaled1797.toList = true := Eq.refl true

private theorem margin1797 : marginCheck 15 (adjData adj1797) scaled1797.toList = true := Eq.refl true

private def vertices1797 : Vector code1797.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1797.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1797.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1797.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1797.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1797.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1797.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1797.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1797.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1797.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1797.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1797.extra 0))⟩]

private def edges1797 : List (code1797.Vertex × code1797.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1797.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1797.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1797.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1797.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1797.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1797.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1797.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1797.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1797.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1797.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1797.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1797.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1797.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1797.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1797.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1797.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1797.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1797.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1797.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1797.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1797.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1797.extra 4))⟩, Sum.inl 3)]

private theorem increasing1797 : MostafaCompact.increasing (vertices1797.toList.map (vertexKey code1797)) = true := Eq.refl true

private theorem verticesChecked1797 : (letI := codeOrder code1797; vertexVector code1797.Vertex) = vertices1797 :=
  vertexVector_of_increasing code1797 vertices1797 increasing1797

private theorem edgesChecked1797 : ((orderedEdges code1797) == edges1797) = true := Eq.refl true

private theorem adjRaw1797 : ((predecessorsFrom code1797 vertices1797 edges1797).toList == adj1797.toList) = true := Eq.refl true

private theorem adjChecked1797 : (letI := codeOrder code1797; indexedPredecessors code1797.graph) = adj1797 := by
  rw [← predecessorsFrom_eq, verticesChecked1797, beq_iff_eq.mp edgesChecked1797]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1797)

private theorem serial1797 : serialCode code1797 = [22, 289, 305, 561, 562] := Eq.refl [22, 289, 305, 561, 562]

private theorem decoded1797 : decodeKey 4 [22, 289, 305, 561, 562] = some code1797 := by
  rw [← serial1797]
  exact decodeKey_serial code1797 (by decide) (by decide +kernel)

private def code1798 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 1, 2, 0, 2].get⟩

private def adj1798 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 14], [1, 7], [5, 6, 12], [2, 4], [4, 9, 13], [3, 10], [2, 9], [6, 8], [7, 11], [10, 14], [4, 13], [6, 12], [2, 11]]

private def witness1798 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (9, 1), (8, 1), (10, 2), (3, 1), (8, 1), (9, 1), (4, 1), (5, 1), (10, 1), (11, 3), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (8, 1), (7, 1), (9, 2), (2, 1), (7, 1), (8, 1), (3, 1), (4, 1), (9, 1), (10, 3), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (2, 1), (1, 1), (3, 2), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 3), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (7, 1), (6, 1), (8, 2), (1, 1), (6, 1), (7, 1), (2, 1), (3, 1), (8, 1), (9, 3), (4, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (0, 1), (1, 1), (1, 1), (6, 1), (3, 2), (2, 1), (5, 1), (4, 1), (1, 1), (2, 2), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (3, 2), (8, 2), (1, 1), (2, 1), (0, 1), (7, 2), (2, 1), (1, 1), (6, 2), (5, 2), (2, 2), (1, 1), (4, 2)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 2), (0, 1), (5, 1), (6, 1), (1, 1), (2, 1), (7, 1), (8, 3), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (3, 2), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 3), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 1), (3, 2), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 2), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (0, 1), (1, 1), (6, 1), (7, 3), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 2), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (5, 1), (6, 3), (1, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (1, 1), (2, 1), (2, 2), (7, 1), (4, 3), (3, 2), (6, 1), (5, 1), (0, 1), (1, 1), (4, 1)], #v[(11, 3), (10, 3), (4, 3), (9, 3), (2, 2), (3, 2), (1, 1), (8, 3), (3, 1), (2, 1), (7, 3), (6, 3), (1, 1), (0, 1), (5, 3)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 3), (0, 1)]]

private def scaled1798 : Vector Nat 15 := #v[0, 78, 308, 144, 135, 157, 72, 198, 91, 59, 240, 270, 22, 8, 288]

private theorem bfs1798 : bfsCheck 15 (adjData adj1798) (witnessData witness1798) = true := Eq.refl true

private theorem scores1798 : scoresCheck 15 6 (witnessData witness1798) scaled1798.toList = true := Eq.refl true

private theorem margin1798 : marginCheck 15 (adjData adj1798) scaled1798.toList = true := Eq.refl true

private def vertices1798 : Vector code1798.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1798.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1798.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1798.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1798.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1798.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1798.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1798.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1798.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1798.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1798.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1798.extra 0))⟩]

private def edges1798 : List (code1798.Vertex × code1798.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1798.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1798.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1798.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1798.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1798.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1798.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1798.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1798.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1798.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1798.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1798.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1798.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1798.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1798.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1798.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1798.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1798.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1798.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1798.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1798.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1798.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1798.extra 4))⟩, Sum.inl 3)]

private theorem increasing1798 : MostafaCompact.increasing (vertices1798.toList.map (vertexKey code1798)) = true := Eq.refl true

private theorem verticesChecked1798 : (letI := codeOrder code1798; vertexVector code1798.Vertex) = vertices1798 :=
  vertexVector_of_increasing code1798 vertices1798 increasing1798

private theorem edgesChecked1798 : ((orderedEdges code1798) == edges1798) = true := Eq.refl true

private theorem adjRaw1798 : ((predecessorsFrom code1798 vertices1798 edges1798).toList == adj1798.toList) = true := Eq.refl true

private theorem adjChecked1798 : (letI := codeOrder code1798; indexedPredecessors code1798.graph) = adj1798 := by
  rw [← predecessorsFrom_eq, verticesChecked1798, beq_iff_eq.mp edgesChecked1798]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1798)

private theorem serial1798 : serialCode code1798 = [22, 289, 306, 560, 562] := Eq.refl [22, 289, 306, 560, 562]

private theorem decoded1798 : decodeKey 4 [22, 289, 306, 560, 562] = some code1798 := by
  rw [← serial1798]
  exact decodeKey_serial code1798 (by decide) (by decide +kernel)

private def code1799 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 1, 2, 1, 1].get⟩

private def adj1799 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 14], [1, 7], [5, 11, 13], [2, 4], [9, 11, 13], [3, 10], [2, 9], [6, 8], [7, 12], [4, 6], [10, 14], [4, 6], [2, 12]]

private def witness1799 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (9, 1), (8, 1), (10, 1), (3, 1), (8, 1), (9, 1), (4, 1), (10, 1), (5, 1), (10, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (8, 1), (7, 1), (9, 1), (2, 1), (7, 1), (8, 1), (3, 1), (9, 1), (4, 1), (9, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (2, 1), (1, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (7, 1), (6, 1), (8, 1), (1, 1), (6, 1), (7, 1), (2, 1), (8, 1), (3, 1), (8, 1), (4, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (0, 1), (1, 1), (2, 2), (6, 1), (3, 1), (3, 2), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (3, 2), (5, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (2, 2), (3, 2), (0, 1), (7, 1), (2, 1), (1, 1), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 1), (0, 1), (5, 1), (6, 1), (1, 1), (7, 1), (2, 1), (7, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (3, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (3, 2), (3, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (0, 1), (6, 1), (1, 1), (6, 1), (2, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (1, 1), (2, 1), (1, 1), (7, 1), (3, 1), (2, 1), (6, 1), (0, 1), (5, 1), (2, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (5, 1), (0, 1), (5, 1), (1, 1)], #v[(10, 1), (9, 1), (3, 1), (8, 1), (1, 1), (2, 1), (1, 1), (7, 1), (3, 1), (2, 1), (6, 1), (2, 2), (5, 1), (0, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (0, 1)]]

private def scaled1799 : Vector Nat 15 := #v[0, 26, 104, 48, 39, 50, 11, 66, 34, 22, 80, 3, 90, 3, 96]

private theorem bfs1799 : bfsCheck 15 (adjData adj1799) (witnessData witness1799) = true := Eq.refl true

private theorem scores1799 : scoresCheck 15 2 (witnessData witness1799) scaled1799.toList = true := Eq.refl true

private theorem margin1799 : marginCheck 15 (adjData adj1799) scaled1799.toList = true := Eq.refl true

private def vertices1799 : Vector code1799.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1799.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1799.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1799.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1799.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1799.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1799.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1799.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1799.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1799.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1799.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1799.extra 0))⟩]

private def edges1799 : List (code1799.Vertex × code1799.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1799.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1799.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1799.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1799.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1799.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1799.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1799.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1799.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1799.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1799.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1799.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code1799.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1799.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1799.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1799.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1799.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1799.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1799.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1799.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1799.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1799.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1799.extra 4))⟩, Sum.inl 3)]

private theorem increasing1799 : MostafaCompact.increasing (vertices1799.toList.map (vertexKey code1799)) = true := Eq.refl true

private theorem verticesChecked1799 : (letI := codeOrder code1799; vertexVector code1799.Vertex) = vertices1799 :=
  vertexVector_of_increasing code1799 vertices1799 increasing1799

private theorem edgesChecked1799 : ((orderedEdges code1799) == edges1799) = true := Eq.refl true

private theorem adjRaw1799 : ((predecessorsFrom code1799 vertices1799 edges1799).toList == adj1799.toList) = true := Eq.refl true

private theorem adjChecked1799 : (letI := codeOrder code1799; indexedPredecessors code1799.graph) = adj1799 := by
  rw [← predecessorsFrom_eq, verticesChecked1799, beq_iff_eq.mp edgesChecked1799]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1799)

private theorem serial1799 : serialCode code1799 = [22, 289, 306, 561, 561] := Eq.refl [22, 289, 306, 561, 561]

private theorem decoded1799 : decodeKey 4 [22, 289, 306, 561, 561] = some code1799 := by
  rw [← serial1799]
  exact decodeKey_serial code1799 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1788).take 12 = [[22, 288, 304, 562, 563], [22, 288, 305, 560, 564], [22, 288, 305, 561, 563], [22, 288, 305, 562, 562], [22, 288, 306, 560, 563], [22, 288, 306, 561, 562], [22, 288, 307, 560, 562], [22, 288, 307, 561, 561], [22, 289, 305, 560, 563], [22, 289, 305, 561, 562], [22, 289, 306, 560, 562], [22, 289, 306, 561, 561]] :=
  Eq.refl [[22, 288, 304, 562, 563], [22, 288, 305, 560, 564], [22, 288, 305, 561, 563], [22, 288, 305, 562, 562], [22, 288, 306, 560, 563], [22, 288, 306, 561, 562], [22, 288, 307, 560, 562], [22, 288, 307, 561, 561], [22, 289, 305, 560, 563], [22, 289, 305, 561, 562], [22, 289, 306, 560, 562], [22, 289, 306, 561, 561]]

theorem slice1788 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1788 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1788 (MostafaFinal.strict_of_compact code1788 adj1788 witness1788
    scaled1788 2 adjChecked1788.symm bfs1788 scores1788 margin1788)
  (scoresOn_cons decoded1789 (MostafaFinal.strict_of_compact code1789 adj1789 witness1789
    scaled1789 6 adjChecked1789.symm bfs1789 scores1789 margin1789)
  (scoresOn_cons decoded1790 (MostafaFinal.strict_of_compact code1790 adj1790 witness1790
    scaled1790 2 adjChecked1790.symm bfs1790 scores1790 margin1790)
  (scoresOn_cons decoded1791 (MostafaFinal.strict_of_compact code1791 adj1791 witness1791
    scaled1791 6 adjChecked1791.symm bfs1791 scores1791 margin1791)
  (scoresOn_cons decoded1792 (MostafaFinal.strict_of_compact code1792 adj1792 witness1792
    scaled1792 2 adjChecked1792.symm bfs1792 scores1792 margin1792)
  (scoresOn_cons decoded1793 (MostafaFinal.strict_of_compact code1793 adj1793 witness1793
    scaled1793 2 adjChecked1793.symm bfs1793 scores1793 margin1793)
  (scoresOn_cons decoded1794 (MostafaFinal.strict_of_compact code1794 adj1794 witness1794
    scaled1794 6 adjChecked1794.symm bfs1794 scores1794 margin1794)
  (scoresOn_cons decoded1795 (MostafaFinal.strict_of_compact code1795 adj1795 witness1795
    scaled1795 2 adjChecked1795.symm bfs1795 scores1795 margin1795)
  (scoresOn_cons decoded1796 (MostafaFinal.strict_of_compact code1796 adj1796 witness1796
    scaled1796 2 adjChecked1796.symm bfs1796 scores1796 margin1796)
  (scoresOn_cons decoded1797 (MostafaFinal.strict_of_compact code1797 adj1797 witness1797
    scaled1797 2 adjChecked1797.symm bfs1797 scores1797 margin1797)
  (scoresOn_cons decoded1798 (MostafaFinal.strict_of_compact code1798 adj1798 witness1798
    scaled1798 6 adjChecked1798.symm bfs1798 scores1798 margin1798)
  (scoresOn_cons decoded1799 (MostafaFinal.strict_of_compact code1799 adj1799 witness1799
    scaled1799 2 adjChecked1799.symm bfs1799 scores1799 margin1799)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1788N12
