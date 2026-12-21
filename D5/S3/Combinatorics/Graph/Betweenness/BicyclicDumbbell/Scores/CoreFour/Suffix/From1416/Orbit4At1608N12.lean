/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1608N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1608 through 1619. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1608N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1608 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 2, 3].get⟩

private def adj1608 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 10, 12], [2, 6], [9, 11, 14], [3, 4], [2, 8], [7, 9], [5, 8], [3, 11], [5, 10], [3, 13], [12, 14], [5, 13]]

private def witness1608 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (5, 2), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (5, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1608 : Vector Nat 15 := #v[0, 26, 66, 54, 44, 46, 46, 36, 36, 38, 20, 18, 20, 14, 16]

private theorem bfs1608 : bfsCheck 15 (adjData adj1608) (witnessData witness1608) = true := Eq.refl true

private theorem scores1608 : scoresCheck 15 2 (witnessData witness1608) scaled1608.toList = true := Eq.refl true

private theorem margin1608 : marginCheck 15 (adjData adj1608) scaled1608.toList = true := Eq.refl true

private def vertices1608 : Vector code1608.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1608.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1608.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1608.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1608.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1608.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1608.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1608.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1608.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1608.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1608.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1608.extra 4))⟩]

private def edges1608 : List (code1608.Vertex × code1608.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1608.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1608.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1608.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1608.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1608.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1608.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1608.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1608.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1608.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1608.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1608.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1608.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1608.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1608.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1608.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1608.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1608.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1608.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1608.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1608.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1608.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1608.extra 4))⟩, Sum.inl 3)]

private theorem increasing1608 : MostafaCompact.increasing (vertices1608.toList.map (vertexKey code1608)) = true := Eq.refl true

private theorem verticesChecked1608 : (letI := codeOrder code1608; vertexVector code1608.Vertex) = vertices1608 :=
  vertexVector_of_increasing code1608 vertices1608 increasing1608

private theorem edgesChecked1608 : ((orderedEdges code1608) == edges1608) = true := Eq.refl true

private theorem adjRaw1608 : ((predecessorsFrom code1608 vertices1608 edges1608).toList == adj1608.toList) = true := Eq.refl true

private theorem adjChecked1608 : (letI := codeOrder code1608; indexedPredecessors code1608.graph) = adj1608 := by
  rw [← predecessorsFrom_eq, verticesChecked1608, beq_iff_eq.mp edgesChecked1608]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1608)

private theorem serial1608 : serialCode code1608 = [17, 290, 307, 562, 563] := Eq.refl [17, 290, 307, 562, 563]

private theorem decoded1608 : decodeKey 4 [17, 290, 307, 562, 563] = some code1608 := by
  rw [← serial1608]
  exact decodeKey_serial code1608 (by decide) (by decide +kernel)

private def code1609 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 4, 0, 4].get⟩

private def adj1609 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 11], [2, 6], [3, 10, 14], [3, 4], [2, 8], [7, 9], [8, 10], [5, 9], [3, 12], [11, 13], [12, 14], [5, 13]]

private def witness1609 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (6, 1), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (4, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1609 : Vector Nat 15 := #v[0, 26, 64, 73, 52, 59, 56, 24, 24, 28, 32, 24, 9, 7, 20]

private theorem bfs1609 : bfsCheck 15 (adjData adj1609) (witnessData witness1609) = true := Eq.refl true

private theorem scores1609 : scoresCheck 15 2 (witnessData witness1609) scaled1609.toList = true := Eq.refl true

private theorem margin1609 : marginCheck 15 (adjData adj1609) scaled1609.toList = true := Eq.refl true

private def vertices1609 : Vector code1609.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1609.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1609.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1609.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1609.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1609.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1609.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1609.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1609.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1609.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1609.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1609.extra 4))⟩]

private def edges1609 : List (code1609.Vertex × code1609.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1609.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1609.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1609.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1609.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1609.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1609.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1609.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1609.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1609.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1609.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1609.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1609.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1609.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1609.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1609.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1609.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1609.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1609.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1609.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1609.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1609.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1609.extra 4))⟩, Sum.inl 3)]

private theorem increasing1609 : MostafaCompact.increasing (vertices1609.toList.map (vertexKey code1609)) = true := Eq.refl true

private theorem verticesChecked1609 : (letI := codeOrder code1609; vertexVector code1609.Vertex) = vertices1609 :=
  vertexVector_of_increasing code1609 vertices1609 increasing1609

private theorem edgesChecked1609 : ((orderedEdges code1609) == edges1609) = true := Eq.refl true

private theorem adjRaw1609 : ((predecessorsFrom code1609 vertices1609 edges1609).toList == adj1609.toList) = true := Eq.refl true

private theorem adjChecked1609 : (letI := codeOrder code1609; indexedPredecessors code1609.graph) = adj1609 := by
  rw [← predecessorsFrom_eq, verticesChecked1609, beq_iff_eq.mp edgesChecked1609]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1609)

private theorem serial1609 : serialCode code1609 = [17, 290, 308, 560, 564] := Eq.refl [17, 290, 308, 560, 564]

private theorem decoded1609 : decodeKey 4 [17, 290, 308, 560, 564] = some code1609 := by
  rw [← serial1609]
  exact decodeKey_serial code1609 (by decide) (by decide +kernel)

private def code1610 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 4, 1, 3].get⟩

private def adj1610 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 11, 12], [2, 6], [10, 11, 14], [3, 4], [2, 8], [7, 9], [8, 10], [5, 9], [3, 5], [3, 13], [12, 14], [5, 13]]

private def witness1610 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 3)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 3)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 3), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 1), (6, 3), (5, 2), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 3), (7, 3), (6, 3), (3, 2), (5, 2), (1, 1), (4, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1610 : Vector Nat 15 := #v[0, 78, 203, 181, 149, 139, 155, 98, 93, 97, 103, 80, 57, 32, 41]

private theorem bfs1610 : bfsCheck 15 (adjData adj1610) (witnessData witness1610) = true := Eq.refl true

private theorem scores1610 : scoresCheck 15 6 (witnessData witness1610) scaled1610.toList = true := Eq.refl true

private theorem margin1610 : marginCheck 15 (adjData adj1610) scaled1610.toList = true := Eq.refl true

private def vertices1610 : Vector code1610.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1610.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1610.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1610.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1610.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1610.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1610.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1610.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1610.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1610.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1610.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1610.extra 4))⟩]

private def edges1610 : List (code1610.Vertex × code1610.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1610.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1610.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1610.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1610.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1610.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1610.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1610.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1610.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1610.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1610.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1610.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1610.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1610.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1610.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1610.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1610.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1610.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1610.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1610.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1610.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1610.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1610.extra 4))⟩, Sum.inl 3)]

private theorem increasing1610 : MostafaCompact.increasing (vertices1610.toList.map (vertexKey code1610)) = true := Eq.refl true

private theorem verticesChecked1610 : (letI := codeOrder code1610; vertexVector code1610.Vertex) = vertices1610 :=
  vertexVector_of_increasing code1610 vertices1610 increasing1610

private theorem edgesChecked1610 : ((orderedEdges code1610) == edges1610) = true := Eq.refl true

private theorem adjRaw1610 : ((predecessorsFrom code1610 vertices1610 edges1610).toList == adj1610.toList) = true := Eq.refl true

private theorem adjChecked1610 : (letI := codeOrder code1610; indexedPredecessors code1610.graph) = adj1610 := by
  rw [← predecessorsFrom_eq, verticesChecked1610, beq_iff_eq.mp edgesChecked1610]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1610)

private theorem serial1610 : serialCode code1610 = [17, 290, 308, 561, 563] := Eq.refl [17, 290, 308, 561, 563]

private theorem decoded1610 : decodeKey 4 [17, 290, 308, 561, 563] = some code1610 := by
  rw [← serial1610]
  exact decodeKey_serial code1610 (by decide) (by decide +kernel)

private def code1611 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 4, 2, 2].get⟩

private def adj1611 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 11, 13], [2, 6], [10, 12, 14], [3, 4], [2, 8], [7, 9], [8, 10], [5, 9], [3, 12], [5, 11], [3, 14], [5, 13]]

private def witness1611 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (7, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 1), (5, 1), (5, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 2), (5, 2), (0, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (0, 1), (3, 1), (4, 1), (5, 1), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (5, 1), (1, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1611 : Vector Nat 15 := #v[0, 26, 70, 54, 50, 38, 50, 36, 34, 34, 34, 19, 15, 19, 15]

private theorem bfs1611 : bfsCheck 15 (adjData adj1611) (witnessData witness1611) = true := Eq.refl true

private theorem scores1611 : scoresCheck 15 2 (witnessData witness1611) scaled1611.toList = true := Eq.refl true

private theorem margin1611 : marginCheck 15 (adjData adj1611) scaled1611.toList = true := Eq.refl true

private def vertices1611 : Vector code1611.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1611.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1611.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1611.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1611.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1611.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1611.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1611.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1611.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1611.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1611.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1611.extra 4))⟩]

private def edges1611 : List (code1611.Vertex × code1611.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1611.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1611.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1611.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1611.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1611.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1611.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1611.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1611.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1611.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1611.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1611.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1611.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1611.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1611.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1611.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1611.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1611.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1611.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1611.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1611.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1611.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1611.extra 4))⟩, Sum.inl 3)]

private theorem increasing1611 : MostafaCompact.increasing (vertices1611.toList.map (vertexKey code1611)) = true := Eq.refl true

private theorem verticesChecked1611 : (letI := codeOrder code1611; vertexVector code1611.Vertex) = vertices1611 :=
  vertexVector_of_increasing code1611 vertices1611 increasing1611

private theorem edgesChecked1611 : ((orderedEdges code1611) == edges1611) = true := Eq.refl true

private theorem adjRaw1611 : ((predecessorsFrom code1611 vertices1611 edges1611).toList == adj1611.toList) = true := Eq.refl true

private theorem adjChecked1611 : (letI := codeOrder code1611; indexedPredecessors code1611.graph) = adj1611 := by
  rw [← predecessorsFrom_eq, verticesChecked1611, beq_iff_eq.mp edgesChecked1611]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1611)

private theorem serial1611 : serialCode code1611 = [17, 290, 308, 562, 562] := Eq.refl [17, 290, 308, 562, 562]

private theorem decoded1611 : decodeKey 4 [17, 290, 308, 562, 562] = some code1611 := by
  rw [← serial1611]
  exact decodeKey_serial code1611 (by decide) (by decide +kernel)

private def code1612 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 5, 0, 3].get⟩

private def adj1612 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 12], [2, 6], [3, 11, 14], [3, 4], [2, 8], [7, 9], [8, 10], [9, 11], [5, 10], [3, 13], [12, 14], [5, 13]]

private def witness1612 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1612 : Vector Nat 15 := #v[0, 26, 70, 67, 54, 55, 56, 31, 27, 28, 30, 34, 14, 2, 10]

private theorem bfs1612 : bfsCheck 15 (adjData adj1612) (witnessData witness1612) = true := Eq.refl true

private theorem scores1612 : scoresCheck 15 2 (witnessData witness1612) scaled1612.toList = true := Eq.refl true

private theorem margin1612 : marginCheck 15 (adjData adj1612) scaled1612.toList = true := Eq.refl true

private def vertices1612 : Vector code1612.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1612.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1612.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1612.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1612.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1612.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1612.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1612.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1612.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1612.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1612.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1612.extra 4))⟩]

private def edges1612 : List (code1612.Vertex × code1612.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1612.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1612.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1612.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1612.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1612.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1612.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1612.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1612.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1612.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1612.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1612.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1612.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1612.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1612.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1612.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1612.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1612.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1612.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1612.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1612.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1612.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1612.extra 4))⟩, Sum.inl 3)]

private theorem increasing1612 : MostafaCompact.increasing (vertices1612.toList.map (vertexKey code1612)) = true := Eq.refl true

private theorem verticesChecked1612 : (letI := codeOrder code1612; vertexVector code1612.Vertex) = vertices1612 :=
  vertexVector_of_increasing code1612 vertices1612 increasing1612

private theorem edgesChecked1612 : ((orderedEdges code1612) == edges1612) = true := Eq.refl true

private theorem adjRaw1612 : ((predecessorsFrom code1612 vertices1612 edges1612).toList == adj1612.toList) = true := Eq.refl true

private theorem adjChecked1612 : (letI := codeOrder code1612; indexedPredecessors code1612.graph) = adj1612 := by
  rw [← predecessorsFrom_eq, verticesChecked1612, beq_iff_eq.mp edgesChecked1612]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1612)

private theorem serial1612 : serialCode code1612 = [17, 290, 309, 560, 563] := Eq.refl [17, 290, 309, 560, 563]

private theorem decoded1612 : decodeKey 4 [17, 290, 309, 560, 563] = some code1612 := by
  rw [← serial1612]
  exact decodeKey_serial code1612 (by decide) (by decide +kernel)

private def code1613 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 5, 1, 2].get⟩

private def adj1613 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 11, 13], [2, 6], [11, 12, 14], [3, 4], [2, 8], [7, 9], [8, 10], [9, 12], [3, 5], [5, 10], [3, 14], [5, 13]]

private def witness1613 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (7, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (5, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1613 : Vector Nat 15 := #v[0, 26, 72, 54, 52, 38, 52, 37, 33, 32, 32, 24, 32, 13, 9]

private theorem bfs1613 : bfsCheck 15 (adjData adj1613) (witnessData witness1613) = true := Eq.refl true

private theorem scores1613 : scoresCheck 15 2 (witnessData witness1613) scaled1613.toList = true := Eq.refl true

private theorem margin1613 : marginCheck 15 (adjData adj1613) scaled1613.toList = true := Eq.refl true

private def vertices1613 : Vector code1613.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1613.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1613.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1613.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1613.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1613.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1613.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1613.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1613.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1613.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1613.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1613.extra 4))⟩]

private def edges1613 : List (code1613.Vertex × code1613.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1613.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1613.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1613.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1613.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1613.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1613.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1613.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1613.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1613.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1613.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1613.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1613.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1613.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1613.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1613.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1613.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1613.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1613.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1613.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1613.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1613.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1613.extra 4))⟩, Sum.inl 3)]

private theorem increasing1613 : MostafaCompact.increasing (vertices1613.toList.map (vertexKey code1613)) = true := Eq.refl true

private theorem verticesChecked1613 : (letI := codeOrder code1613; vertexVector code1613.Vertex) = vertices1613 :=
  vertexVector_of_increasing code1613 vertices1613 increasing1613

private theorem edgesChecked1613 : ((orderedEdges code1613) == edges1613) = true := Eq.refl true

private theorem adjRaw1613 : ((predecessorsFrom code1613 vertices1613 edges1613).toList == adj1613.toList) = true := Eq.refl true

private theorem adjChecked1613 : (letI := codeOrder code1613; indexedPredecessors code1613.graph) = adj1613 := by
  rw [← predecessorsFrom_eq, verticesChecked1613, beq_iff_eq.mp edgesChecked1613]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1613)

private theorem serial1613 : serialCode code1613 = [17, 290, 309, 561, 562] := Eq.refl [17, 290, 309, 561, 562]

private theorem decoded1613 : decodeKey 4 [17, 290, 309, 561, 562] = some code1613 := by
  rw [← serial1613]
  exact decodeKey_serial code1613 (by decide) (by decide +kernel)

private def code1614 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 6, 0, 2].get⟩

private def adj1614 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 12], [2, 6], [3, 13, 14], [3, 4], [2, 8], [7, 9], [8, 10], [9, 11], [10, 14], [3, 13], [5, 12], [5, 11]]

private def witness1614 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (6, 1), (7, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (6, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (6, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled1614 : Vector Nat 15 := #v[0, 26, 74, 59, 54, 49, 54, 38, 32, 30, 30, 30, 7, 5, 34]

private theorem bfs1614 : bfsCheck 15 (adjData adj1614) (witnessData witness1614) = true := Eq.refl true

private theorem scores1614 : scoresCheck 15 2 (witnessData witness1614) scaled1614.toList = true := Eq.refl true

private theorem margin1614 : marginCheck 15 (adjData adj1614) scaled1614.toList = true := Eq.refl true

private def vertices1614 : Vector code1614.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1614.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1614.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1614.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1614.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1614.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1614.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1614.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1614.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1614.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1614.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1614.extra 2))⟩]

private def edges1614 : List (code1614.Vertex × code1614.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1614.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1614.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1614.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1614.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1614.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1614.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1614.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1614.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1614.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1614.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1614.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1614.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1614.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1614.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1614.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1614.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1614.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1614.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1614.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1614.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1614.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1614.extra 4))⟩, Sum.inl 3)]

private theorem increasing1614 : MostafaCompact.increasing (vertices1614.toList.map (vertexKey code1614)) = true := Eq.refl true

private theorem verticesChecked1614 : (letI := codeOrder code1614; vertexVector code1614.Vertex) = vertices1614 :=
  vertexVector_of_increasing code1614 vertices1614 increasing1614

private theorem edgesChecked1614 : ((orderedEdges code1614) == edges1614) = true := Eq.refl true

private theorem adjRaw1614 : ((predecessorsFrom code1614 vertices1614 edges1614).toList == adj1614.toList) = true := Eq.refl true

private theorem adjChecked1614 : (letI := codeOrder code1614; indexedPredecessors code1614.graph) = adj1614 := by
  rw [← predecessorsFrom_eq, verticesChecked1614, beq_iff_eq.mp edgesChecked1614]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1614)

private theorem serial1614 : serialCode code1614 = [17, 290, 310, 560, 562] := Eq.refl [17, 290, 310, 560, 562]

private theorem decoded1614 : decodeKey 4 [17, 290, 310, 560, 562] = some code1614 := by
  rw [← serial1614]
  exact decodeKey_serial code1614 (by decide) (by decide +kernel)

private def code1615 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 6, 1, 1].get⟩

private def adj1615 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 11, 13], [2, 6], [11, 13, 14], [3, 4], [2, 8], [7, 9], [8, 10], [9, 12], [3, 5], [10, 14], [3, 5], [5, 12]]

private def witness1615 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (7, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (6, 1), (8, 3)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (7, 3)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (6, 3)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 3), (5, 2), (1, 1), (4, 2), (1, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 3), (3, 1), (5, 2)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (3, 2), (6, 3), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (5, 1), (6, 3), (2, 1), (5, 2), (2, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (6, 3), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (3, 1), (6, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (6, 3), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (5, 1), (3, 1), (6, 3), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 2), (6, 3), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(8, 3), (7, 3), (6, 3), (3, 2), (5, 2), (1, 1), (4, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled1615 : Vector Nat 15 := #v[0, 78, 226, 153, 158, 117, 154, 126, 110, 102, 98, 50, 94, 50, 98]

private theorem bfs1615 : bfsCheck 15 (adjData adj1615) (witnessData witness1615) = true := Eq.refl true

private theorem scores1615 : scoresCheck 15 6 (witnessData witness1615) scaled1615.toList = true := Eq.refl true

private theorem margin1615 : marginCheck 15 (adjData adj1615) scaled1615.toList = true := Eq.refl true

private def vertices1615 : Vector code1615.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1615.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1615.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1615.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1615.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1615.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1615.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1615.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1615.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1615.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1615.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1615.extra 2))⟩]

private def edges1615 : List (code1615.Vertex × code1615.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1615.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1615.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1615.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1615.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1615.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1615.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1615.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1615.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1615.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1615.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1615.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1615.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1615.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1615.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1615.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1615.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1615.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1615.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1615.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1615.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1615.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1615.extra 4))⟩, Sum.inl 3)]

private theorem increasing1615 : MostafaCompact.increasing (vertices1615.toList.map (vertexKey code1615)) = true := Eq.refl true

private theorem verticesChecked1615 : (letI := codeOrder code1615; vertexVector code1615.Vertex) = vertices1615 :=
  vertexVector_of_increasing code1615 vertices1615 increasing1615

private theorem edgesChecked1615 : ((orderedEdges code1615) == edges1615) = true := Eq.refl true

private theorem adjRaw1615 : ((predecessorsFrom code1615 vertices1615 edges1615).toList == adj1615.toList) = true := Eq.refl true

private theorem adjChecked1615 : (letI := codeOrder code1615; indexedPredecessors code1615.graph) = adj1615 := by
  rw [← predecessorsFrom_eq, verticesChecked1615, beq_iff_eq.mp edgesChecked1615]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1615)

private theorem serial1615 : serialCode code1615 = [17, 290, 310, 561, 561] := Eq.refl [17, 290, 310, 561, 561]

private theorem decoded1615 : decodeKey 4 [17, 290, 310, 561, 561] = some code1615 := by
  rw [← serial1615]
  exact decodeKey_serial code1615 (by decide) (by decide +kernel)

private def code1616 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 3, 0, 4].get⟩

private def adj1616 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 8], [5, 7, 11], [2, 6], [3, 10, 14], [4, 7], [3, 6], [2, 9], [8, 10], [5, 9], [3, 12], [11, 13], [12, 14], [5, 13]]

private def witness1616 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (4, 1), (3, 1), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (3, 2), (6, 2), (2, 1), (5, 2), (4, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1616 : Vector Nat 15 := #v[0, 26, 60, 61, 36, 61, 40, 44, 36, 40, 44, 22, 7, 7, 22]

private theorem bfs1616 : bfsCheck 15 (adjData adj1616) (witnessData witness1616) = true := Eq.refl true

private theorem scores1616 : scoresCheck 15 2 (witnessData witness1616) scaled1616.toList = true := Eq.refl true

private theorem margin1616 : marginCheck 15 (adjData adj1616) scaled1616.toList = true := Eq.refl true

private def vertices1616 : Vector code1616.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1616.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1616.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1616.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1616.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1616.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1616.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1616.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1616.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1616.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1616.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1616.extra 4))⟩]

private def edges1616 : List (code1616.Vertex × code1616.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1616.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1616.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1616.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1616.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1616.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1616.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1616.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1616.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1616.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1616.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1616.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1616.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1616.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1616.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1616.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1616.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1616.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1616.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1616.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1616.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1616.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1616.extra 4))⟩, Sum.inl 3)]

private theorem increasing1616 : MostafaCompact.increasing (vertices1616.toList.map (vertexKey code1616)) = true := Eq.refl true

private theorem verticesChecked1616 : (letI := codeOrder code1616; vertexVector code1616.Vertex) = vertices1616 :=
  vertexVector_of_increasing code1616 vertices1616 increasing1616

private theorem edgesChecked1616 : ((orderedEdges code1616) == edges1616) = true := Eq.refl true

private theorem adjRaw1616 : ((predecessorsFrom code1616 vertices1616 edges1616).toList == adj1616.toList) = true := Eq.refl true

private theorem adjChecked1616 : (letI := codeOrder code1616; indexedPredecessors code1616.graph) = adj1616 := by
  rw [← predecessorsFrom_eq, verticesChecked1616, beq_iff_eq.mp edgesChecked1616]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1616)

private theorem serial1616 : serialCode code1616 = [17, 291, 307, 560, 564] := Eq.refl [17, 291, 307, 560, 564]

private theorem decoded1616 : decodeKey 4 [17, 291, 307, 560, 564] = some code1616 := by
  rw [← serial1616]
  exact decodeKey_serial code1616 (by decide) (by decide +kernel)

private def code1617 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 3, 1, 3].get⟩

private def adj1617 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 8], [7, 11, 12], [2, 6], [10, 11, 14], [4, 7], [3, 6], [2, 9], [8, 10], [5, 9], [3, 5], [3, 13], [12, 14], [5, 13]]

private def witness1617 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 2), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 2), (0, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (5, 2), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 3), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (3, 1), (2, 1), (6, 3), (5, 2), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (6, 2), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 2), (6, 3), (1, 1), (5, 2), (4, 2), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1617 : Vector Nat 15 := #v[0, 78, 196, 155, 119, 155, 123, 129, 119, 123, 129, 70, 47, 28, 47]

private theorem bfs1617 : bfsCheck 15 (adjData adj1617) (witnessData witness1617) = true := Eq.refl true

private theorem scores1617 : scoresCheck 15 6 (witnessData witness1617) scaled1617.toList = true := Eq.refl true

private theorem margin1617 : marginCheck 15 (adjData adj1617) scaled1617.toList = true := Eq.refl true

private def vertices1617 : Vector code1617.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1617.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1617.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1617.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1617.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1617.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1617.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1617.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1617.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1617.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1617.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1617.extra 4))⟩]

private def edges1617 : List (code1617.Vertex × code1617.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1617.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1617.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1617.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1617.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1617.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1617.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1617.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1617.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1617.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1617.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1617.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1617.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1617.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1617.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1617.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1617.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1617.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1617.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1617.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1617.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1617.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1617.extra 4))⟩, Sum.inl 3)]

private theorem increasing1617 : MostafaCompact.increasing (vertices1617.toList.map (vertexKey code1617)) = true := Eq.refl true

private theorem verticesChecked1617 : (letI := codeOrder code1617; vertexVector code1617.Vertex) = vertices1617 :=
  vertexVector_of_increasing code1617 vertices1617 increasing1617

private theorem edgesChecked1617 : ((orderedEdges code1617) == edges1617) = true := Eq.refl true

private theorem adjRaw1617 : ((predecessorsFrom code1617 vertices1617 edges1617).toList == adj1617.toList) = true := Eq.refl true

private theorem adjChecked1617 : (letI := codeOrder code1617; indexedPredecessors code1617.graph) = adj1617 := by
  rw [← predecessorsFrom_eq, verticesChecked1617, beq_iff_eq.mp edgesChecked1617]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1617)

private theorem serial1617 : serialCode code1617 = [17, 291, 307, 561, 563] := Eq.refl [17, 291, 307, 561, 563]

private theorem decoded1617 : decodeKey 4 [17, 291, 307, 561, 563] = some code1617 := by
  rw [← serial1617]
  exact decodeKey_serial code1617 (by decide) (by decide +kernel)

private def code1618 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 3, 2, 2].get⟩

private def adj1618 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 8], [7, 11, 13], [2, 6], [10, 12, 14], [4, 7], [3, 6], [2, 9], [8, 10], [5, 9], [3, 12], [5, 11], [3, 14], [5, 13]]

private def witness1618 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 1), (7, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (6, 1), (6, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (5, 1), (5, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (5, 1), (0, 1), (5, 2), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 2), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (3, 1), (2, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (4, 1), (1, 1), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1618 : Vector Nat 15 := #v[0, 26, 68, 46, 42, 46, 42, 42, 42, 42, 42, 15, 15, 15, 15]

private theorem bfs1618 : bfsCheck 15 (adjData adj1618) (witnessData witness1618) = true := Eq.refl true

private theorem scores1618 : scoresCheck 15 2 (witnessData witness1618) scaled1618.toList = true := Eq.refl true

private theorem margin1618 : marginCheck 15 (adjData adj1618) scaled1618.toList = true := Eq.refl true

private def vertices1618 : Vector code1618.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1618.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1618.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1618.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1618.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1618.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1618.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1618.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1618.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1618.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1618.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1618.extra 4))⟩]

private def edges1618 : List (code1618.Vertex × code1618.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1618.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1618.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1618.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1618.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1618.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1618.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1618.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1618.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1618.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1618.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1618.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1618.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1618.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1618.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1618.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1618.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1618.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1618.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1618.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1618.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1618.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1618.extra 4))⟩, Sum.inl 3)]

private theorem increasing1618 : MostafaCompact.increasing (vertices1618.toList.map (vertexKey code1618)) = true := Eq.refl true

private theorem verticesChecked1618 : (letI := codeOrder code1618; vertexVector code1618.Vertex) = vertices1618 :=
  vertexVector_of_increasing code1618 vertices1618 increasing1618

private theorem edgesChecked1618 : ((orderedEdges code1618) == edges1618) = true := Eq.refl true

private theorem adjRaw1618 : ((predecessorsFrom code1618 vertices1618 edges1618).toList == adj1618.toList) = true := Eq.refl true

private theorem adjChecked1618 : (letI := codeOrder code1618; indexedPredecessors code1618.graph) = adj1618 := by
  rw [← predecessorsFrom_eq, verticesChecked1618, beq_iff_eq.mp edgesChecked1618]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1618)

private theorem serial1618 : serialCode code1618 = [17, 291, 307, 562, 562] := Eq.refl [17, 291, 307, 562, 562]

private theorem decoded1618 : decodeKey 4 [17, 291, 307, 562, 562] = some code1618 := by
  rw [← serial1618]
  exact decodeKey_serial code1618 (by decide) (by decide +kernel)

private def code1619 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 4, 0, 3].get⟩

private def adj1619 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 8], [5, 7, 12], [2, 6], [3, 11, 14], [4, 7], [3, 6], [2, 9], [8, 10], [9, 11], [5, 10], [3, 13], [12, 14], [5, 13]]

private def witness1619 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (7, 2), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(7, 2), (6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 2), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1619 : Vector Nat 15 := #v[0, 26, 65, 61, 46, 53, 48, 50, 33, 34, 36, 38, 14, 2, 10]

private theorem bfs1619 : bfsCheck 15 (adjData adj1619) (witnessData witness1619) = true := Eq.refl true

private theorem scores1619 : scoresCheck 15 2 (witnessData witness1619) scaled1619.toList = true := Eq.refl true

private theorem margin1619 : marginCheck 15 (adjData adj1619) scaled1619.toList = true := Eq.refl true

private def vertices1619 : Vector code1619.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1619.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1619.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1619.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1619.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1619.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1619.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1619.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1619.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1619.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1619.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1619.extra 4))⟩]

private def edges1619 : List (code1619.Vertex × code1619.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1619.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1619.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1619.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1619.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1619.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1619.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1619.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1619.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1619.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1619.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1619.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1619.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1619.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1619.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1619.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1619.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1619.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1619.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1619.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1619.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1619.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1619.extra 4))⟩, Sum.inl 3)]

private theorem increasing1619 : MostafaCompact.increasing (vertices1619.toList.map (vertexKey code1619)) = true := Eq.refl true

private theorem verticesChecked1619 : (letI := codeOrder code1619; vertexVector code1619.Vertex) = vertices1619 :=
  vertexVector_of_increasing code1619 vertices1619 increasing1619

private theorem edgesChecked1619 : ((orderedEdges code1619) == edges1619) = true := Eq.refl true

private theorem adjRaw1619 : ((predecessorsFrom code1619 vertices1619 edges1619).toList == adj1619.toList) = true := Eq.refl true

private theorem adjChecked1619 : (letI := codeOrder code1619; indexedPredecessors code1619.graph) = adj1619 := by
  rw [← predecessorsFrom_eq, verticesChecked1619, beq_iff_eq.mp edgesChecked1619]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1619)

private theorem serial1619 : serialCode code1619 = [17, 291, 308, 560, 563] := Eq.refl [17, 291, 308, 560, 563]

private theorem decoded1619 : decodeKey 4 [17, 291, 308, 560, 563] = some code1619 := by
  rw [← serial1619]
  exact decodeKey_serial code1619 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1608).take 12 = [[17, 290, 307, 562, 563], [17, 290, 308, 560, 564], [17, 290, 308, 561, 563], [17, 290, 308, 562, 562], [17, 290, 309, 560, 563], [17, 290, 309, 561, 562], [17, 290, 310, 560, 562], [17, 290, 310, 561, 561], [17, 291, 307, 560, 564], [17, 291, 307, 561, 563], [17, 291, 307, 562, 562], [17, 291, 308, 560, 563]] :=
  Eq.refl [[17, 290, 307, 562, 563], [17, 290, 308, 560, 564], [17, 290, 308, 561, 563], [17, 290, 308, 562, 562], [17, 290, 309, 560, 563], [17, 290, 309, 561, 562], [17, 290, 310, 560, 562], [17, 290, 310, 561, 561], [17, 291, 307, 560, 564], [17, 291, 307, 561, 563], [17, 291, 307, 562, 562], [17, 291, 308, 560, 563]]

theorem slice1608 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1608 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1608 (MostafaFinal.strict_of_compact code1608 adj1608 witness1608
    scaled1608 2 adjChecked1608.symm bfs1608 scores1608 margin1608)
  (scoresOn_cons decoded1609 (MostafaFinal.strict_of_compact code1609 adj1609 witness1609
    scaled1609 2 adjChecked1609.symm bfs1609 scores1609 margin1609)
  (scoresOn_cons decoded1610 (MostafaFinal.strict_of_compact code1610 adj1610 witness1610
    scaled1610 6 adjChecked1610.symm bfs1610 scores1610 margin1610)
  (scoresOn_cons decoded1611 (MostafaFinal.strict_of_compact code1611 adj1611 witness1611
    scaled1611 2 adjChecked1611.symm bfs1611 scores1611 margin1611)
  (scoresOn_cons decoded1612 (MostafaFinal.strict_of_compact code1612 adj1612 witness1612
    scaled1612 2 adjChecked1612.symm bfs1612 scores1612 margin1612)
  (scoresOn_cons decoded1613 (MostafaFinal.strict_of_compact code1613 adj1613 witness1613
    scaled1613 2 adjChecked1613.symm bfs1613 scores1613 margin1613)
  (scoresOn_cons decoded1614 (MostafaFinal.strict_of_compact code1614 adj1614 witness1614
    scaled1614 2 adjChecked1614.symm bfs1614 scores1614 margin1614)
  (scoresOn_cons decoded1615 (MostafaFinal.strict_of_compact code1615 adj1615 witness1615
    scaled1615 6 adjChecked1615.symm bfs1615 scores1615 margin1615)
  (scoresOn_cons decoded1616 (MostafaFinal.strict_of_compact code1616 adj1616 witness1616
    scaled1616 2 adjChecked1616.symm bfs1616 scores1616 margin1616)
  (scoresOn_cons decoded1617 (MostafaFinal.strict_of_compact code1617 adj1617 witness1617
    scaled1617 6 adjChecked1617.symm bfs1617 scores1617 margin1617)
  (scoresOn_cons decoded1618 (MostafaFinal.strict_of_compact code1618 adj1618 witness1618
    scaled1618 2 adjChecked1618.symm bfs1618 scores1618 margin1618)
  (scoresOn_cons decoded1619 (MostafaFinal.strict_of_compact code1619 adj1619 witness1619
    scaled1619 2 adjChecked1619.symm bfs1619 scores1619 margin1619)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1608N12
