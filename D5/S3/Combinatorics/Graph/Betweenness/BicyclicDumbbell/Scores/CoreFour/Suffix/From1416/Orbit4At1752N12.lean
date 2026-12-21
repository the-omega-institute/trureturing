/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1752N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1752 through 1763. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1752N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1752 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 2, 0, 4].get⟩

private def adj1752 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 11], [2, 4], [4, 9, 14], [3, 10], [2, 9], [6, 8], [2, 7], [4, 12], [11, 13], [12, 14], [6, 13]]

private def witness1752 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 2), (3, 1), (6, 1), (7, 1), (4, 1), (8, 1), (9, 1), (10, 3), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 2), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1), (8, 1), (9, 3), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (0, 1), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (4, 2), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (3, 2), (6, 1), (5, 3), (4, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 3), (9, 3), (5, 3), (8, 3), (3, 2), (4, 2), (2, 1), (7, 3), (4, 1), (3, 1), (6, 3), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (2, 1), (5, 2), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1752 : Vector Nat 15 := #v[0, 78, 287, 144, 196, 176, 136, 198, 87, 76, 240, 76, 27, 17, 56]

private theorem bfs1752 : bfsCheck 15 (adjData adj1752) (witnessData witness1752) = true := Eq.refl true

private theorem scores1752 : scoresCheck 15 6 (witnessData witness1752) scaled1752.toList = true := Eq.refl true

private theorem margin1752 : marginCheck 15 (adjData adj1752) scaled1752.toList = true := Eq.refl true

private def vertices1752 : Vector code1752.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1752.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1752.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1752.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1752.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1752.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1752.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1752.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1752.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1752.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1752.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1752.extra 4))⟩]

private def edges1752 : List (code1752.Vertex × code1752.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1752.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1752.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1752.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1752.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1752.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1752.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1752.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1752.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1752.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1752.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1752.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1752.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1752.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1752.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1752.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1752.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1752.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1752.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1752.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1752.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1752.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1752.extra 4))⟩, Sum.inl 3)]

private theorem increasing1752 : MostafaCompact.increasing (vertices1752.toList.map (vertexKey code1752)) = true := Eq.refl true

private theorem verticesChecked1752 : (letI := codeOrder code1752; vertexVector code1752.Vertex) = vertices1752 :=
  vertexVector_of_increasing code1752 vertices1752 increasing1752

private theorem edgesChecked1752 : ((orderedEdges code1752) == edges1752) = true := Eq.refl true

private theorem adjRaw1752 : ((predecessorsFrom code1752 vertices1752 edges1752).toList == adj1752.toList) = true := Eq.refl true

private theorem adjChecked1752 : (letI := codeOrder code1752; indexedPredecessors code1752.graph) = adj1752 := by
  rw [← predecessorsFrom_eq, verticesChecked1752, beq_iff_eq.mp edgesChecked1752]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1752)

private theorem serial1752 : serialCode code1752 = [20, 289, 306, 560, 564] := Eq.refl [20, 289, 306, 560, 564]

private theorem decoded1752 : decodeKey 4 [20, 289, 306, 560, 564] = some code1752 := by
  rw [← serial1752]
  exact decodeKey_serial code1752 (by decide) (by decide +kernel)

private def code1753 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 2, 1, 3].get⟩

private def adj1753 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 11, 12], [2, 4], [9, 11, 14], [3, 10], [2, 9], [6, 8], [2, 7], [4, 6], [4, 13], [12, 14], [6, 13]]

private def witness1753 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (4, 1), (8, 1), (8, 1), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1), (7, 1), (8, 1), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (4, 1), (5, 1), (5, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (3, 2), (5, 1), (4, 1), (4, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (2, 1), (6, 1), (4, 1), (3, 1), (5, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 2), (4, 2), (1, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1753 : Vector Nat 15 := #v[0, 26, 98, 48, 53, 52, 33, 66, 38, 32, 80, 10, 19, 6, 9]

private theorem bfs1753 : bfsCheck 15 (adjData adj1753) (witnessData witness1753) = true := Eq.refl true

private theorem scores1753 : scoresCheck 15 2 (witnessData witness1753) scaled1753.toList = true := Eq.refl true

private theorem margin1753 : marginCheck 15 (adjData adj1753) scaled1753.toList = true := Eq.refl true

private def vertices1753 : Vector code1753.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1753.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1753.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1753.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1753.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1753.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1753.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1753.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1753.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1753.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1753.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1753.extra 4))⟩]

private def edges1753 : List (code1753.Vertex × code1753.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1753.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1753.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1753.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1753.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1753.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1753.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1753.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1753.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1753.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1753.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1753.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1753.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1753.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1753.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1753.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1753.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1753.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1753.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1753.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1753.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1753.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1753.extra 4))⟩, Sum.inl 3)]

private theorem increasing1753 : MostafaCompact.increasing (vertices1753.toList.map (vertexKey code1753)) = true := Eq.refl true

private theorem verticesChecked1753 : (letI := codeOrder code1753; vertexVector code1753.Vertex) = vertices1753 :=
  vertexVector_of_increasing code1753 vertices1753 increasing1753

private theorem edgesChecked1753 : ((orderedEdges code1753) == edges1753) = true := Eq.refl true

private theorem adjRaw1753 : ((predecessorsFrom code1753 vertices1753 edges1753).toList == adj1753.toList) = true := Eq.refl true

private theorem adjChecked1753 : (letI := codeOrder code1753; indexedPredecessors code1753.graph) = adj1753 := by
  rw [← predecessorsFrom_eq, verticesChecked1753, beq_iff_eq.mp edgesChecked1753]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1753)

private theorem serial1753 : serialCode code1753 = [20, 289, 306, 561, 563] := Eq.refl [20, 289, 306, 561, 563]

private theorem decoded1753 : decodeKey 4 [20, 289, 306, 561, 563] = some code1753 := by
  rw [← serial1753]
  exact decodeKey_serial code1753 (by decide) (by decide +kernel)

private def code1754 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 2, 2, 2].get⟩

private def adj1754 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 11, 13], [2, 4], [9, 12, 14], [3, 10], [2, 9], [6, 8], [2, 7], [4, 12], [6, 11], [4, 14], [6, 13]]

private def witness1754 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (4, 1), (8, 1), (9, 2), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1), (8, 2), (7, 1), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1), (7, 2), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 2), (4, 1), (3, 1), (4, 3), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 2), (4, 3), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (4, 3), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (4, 2), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (2, 1), (5, 2), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (4, 2), (3, 1), (4, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (2, 1), (5, 2), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1754 : Vector Nat 15 := #v[0, 78, 298, 144, 154, 158, 94, 198, 118, 98, 240, 40, 25, 40, 25]

private theorem bfs1754 : bfsCheck 15 (adjData adj1754) (witnessData witness1754) = true := Eq.refl true

private theorem scores1754 : scoresCheck 15 6 (witnessData witness1754) scaled1754.toList = true := Eq.refl true

private theorem margin1754 : marginCheck 15 (adjData adj1754) scaled1754.toList = true := Eq.refl true

private def vertices1754 : Vector code1754.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1754.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1754.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1754.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1754.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1754.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1754.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1754.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1754.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1754.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1754.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1754.extra 4))⟩]

private def edges1754 : List (code1754.Vertex × code1754.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1754.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1754.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1754.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1754.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1754.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1754.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1754.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1754.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1754.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1754.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1754.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1754.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1754.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1754.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1754.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1754.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1754.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1754.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1754.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1754.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1754.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1754.extra 4))⟩, Sum.inl 3)]

private theorem increasing1754 : MostafaCompact.increasing (vertices1754.toList.map (vertexKey code1754)) = true := Eq.refl true

private theorem verticesChecked1754 : (letI := codeOrder code1754; vertexVector code1754.Vertex) = vertices1754 :=
  vertexVector_of_increasing code1754 vertices1754 increasing1754

private theorem edgesChecked1754 : ((orderedEdges code1754) == edges1754) = true := Eq.refl true

private theorem adjRaw1754 : ((predecessorsFrom code1754 vertices1754 edges1754).toList == adj1754.toList) = true := Eq.refl true

private theorem adjChecked1754 : (letI := codeOrder code1754; indexedPredecessors code1754.graph) = adj1754 := by
  rw [← predecessorsFrom_eq, verticesChecked1754, beq_iff_eq.mp edgesChecked1754]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1754)

private theorem serial1754 : serialCode code1754 = [20, 289, 306, 562, 562] := Eq.refl [20, 289, 306, 562, 562]

private theorem decoded1754 : decodeKey 4 [20, 289, 306, 562, 562] = some code1754 := by
  rw [← serial1754]
  exact decodeKey_serial code1754 (by decide) (by decide +kernel)

private def code1755 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 3, 0, 3].get⟩

private def adj1755 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 6, 12], [2, 4], [4, 10, 14], [3, 11], [2, 9], [8, 10], [6, 9], [2, 7], [4, 13], [12, 14], [6, 13]]

private def witness1755 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (8, 1), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (7, 1), (8, 1), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (6, 1), (7, 1), (7, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (4, 1), (5, 1), (5, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (2, 1), (6, 1), (5, 2), (4, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1755 : Vector Nat 15 := #v[0, 26, 99, 48, 67, 65, 37, 66, 26, 19, 15, 80, 17, 2, 7]

private theorem bfs1755 : bfsCheck 15 (adjData adj1755) (witnessData witness1755) = true := Eq.refl true

private theorem scores1755 : scoresCheck 15 2 (witnessData witness1755) scaled1755.toList = true := Eq.refl true

private theorem margin1755 : marginCheck 15 (adjData adj1755) scaled1755.toList = true := Eq.refl true

private def vertices1755 : Vector code1755.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1755.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1755.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1755.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1755.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1755.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1755.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1755.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1755.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1755.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1755.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1755.extra 4))⟩]

private def edges1755 : List (code1755.Vertex × code1755.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1755.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1755.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1755.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1755.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1755.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1755.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1755.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1755.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1755.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1755.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1755.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1755.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1755.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1755.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1755.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1755.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1755.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1755.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1755.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1755.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1755.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1755.extra 4))⟩, Sum.inl 3)]

private theorem increasing1755 : MostafaCompact.increasing (vertices1755.toList.map (vertexKey code1755)) = true := Eq.refl true

private theorem verticesChecked1755 : (letI := codeOrder code1755; vertexVector code1755.Vertex) = vertices1755 :=
  vertexVector_of_increasing code1755 vertices1755 increasing1755

private theorem edgesChecked1755 : ((orderedEdges code1755) == edges1755) = true := Eq.refl true

private theorem adjRaw1755 : ((predecessorsFrom code1755 vertices1755 edges1755).toList == adj1755.toList) = true := Eq.refl true

private theorem adjChecked1755 : (letI := codeOrder code1755; indexedPredecessors code1755.graph) = adj1755 := by
  rw [← predecessorsFrom_eq, verticesChecked1755, beq_iff_eq.mp edgesChecked1755]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1755)

private theorem serial1755 : serialCode code1755 = [20, 289, 307, 560, 563] := Eq.refl [20, 289, 307, 560, 563]

private theorem decoded1755 : decodeKey 4 [20, 289, 307, 560, 563] = some code1755 := by
  rw [← serial1755]
  exact decodeKey_serial code1755 (by decide) (by decide +kernel)

private def code1756 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 3, 1, 2].get⟩

private def adj1756 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 12, 13], [2, 4], [10, 12, 14], [3, 11], [2, 9], [8, 10], [6, 9], [2, 7], [4, 6], [4, 14], [6, 13]]

private def witness1756 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (9, 2), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (8, 1), (8, 1), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (8, 2), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (7, 1), (7, 1), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (7, 2), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (6, 1), (6, 1), (7, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (0, 1), (6, 2), (3, 1), (2, 1), (1, 1), (5, 2), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 2), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 1), (5, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (4, 2), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (4, 1), (4, 1), (5, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (2, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1756 : Vector Nat 15 := #v[0, 26, 101, 48, 56, 60, 21, 66, 34, 26, 20, 80, 14, 16, 6]

private theorem bfs1756 : bfsCheck 15 (adjData adj1756) (witnessData witness1756) = true := Eq.refl true

private theorem scores1756 : scoresCheck 15 2 (witnessData witness1756) scaled1756.toList = true := Eq.refl true

private theorem margin1756 : marginCheck 15 (adjData adj1756) scaled1756.toList = true := Eq.refl true

private def vertices1756 : Vector code1756.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1756.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1756.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1756.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1756.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1756.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1756.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1756.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1756.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1756.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1756.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1756.extra 4))⟩]

private def edges1756 : List (code1756.Vertex × code1756.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1756.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1756.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1756.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1756.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1756.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1756.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1756.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1756.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1756.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1756.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1756.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1756.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1756.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1756.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1756.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1756.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1756.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1756.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1756.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1756.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1756.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1756.extra 4))⟩, Sum.inl 3)]

private theorem increasing1756 : MostafaCompact.increasing (vertices1756.toList.map (vertexKey code1756)) = true := Eq.refl true

private theorem verticesChecked1756 : (letI := codeOrder code1756; vertexVector code1756.Vertex) = vertices1756 :=
  vertexVector_of_increasing code1756 vertices1756 increasing1756

private theorem edgesChecked1756 : ((orderedEdges code1756) == edges1756) = true := Eq.refl true

private theorem adjRaw1756 : ((predecessorsFrom code1756 vertices1756 edges1756).toList == adj1756.toList) = true := Eq.refl true

private theorem adjChecked1756 : (letI := codeOrder code1756; indexedPredecessors code1756.graph) = adj1756 := by
  rw [← predecessorsFrom_eq, verticesChecked1756, beq_iff_eq.mp edgesChecked1756]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1756)

private theorem serial1756 : serialCode code1756 = [20, 289, 307, 561, 562] := Eq.refl [20, 289, 307, 561, 562]

private theorem decoded1756 : decodeKey 4 [20, 289, 307, 561, 562] = some code1756 := by
  rw [← serial1756]
  exact decodeKey_serial code1756 (by decide) (by decide +kernel)

private def code1757 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 4, 0, 2].get⟩

private def adj1757 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 6, 13], [2, 4], [4, 12, 14], [3, 11], [2, 9], [8, 10], [9, 12], [2, 7], [6, 10], [4, 14], [6, 13]]

private def witness1757 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (9, 2), (8, 1), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (8, 2), (7, 1), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (7, 2), (6, 1), (7, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (0, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (6, 2), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (4, 2), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 3), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 1), (4, 2), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (5, 2), (4, 1), (5, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (2, 1), (1, 1), (5, 2), (0, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 2), (5, 1), (4, 1), (5, 3), (4, 2), (4, 1), (3, 2), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 2), (3, 2), (1, 1), (6, 2), (5, 3), (4, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1757 : Vector Nat 15 := #v[0, 78, 309, 144, 179, 186, 104, 198, 104, 74, 54, 240, 51, 26, 11]

private theorem bfs1757 : bfsCheck 15 (adjData adj1757) (witnessData witness1757) = true := Eq.refl true

private theorem scores1757 : scoresCheck 15 6 (witnessData witness1757) scaled1757.toList = true := Eq.refl true

private theorem margin1757 : marginCheck 15 (adjData adj1757) scaled1757.toList = true := Eq.refl true

private def vertices1757 : Vector code1757.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1757.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1757.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1757.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1757.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1757.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1757.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1757.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1757.extra 0))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1757.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1757.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1757.extra 4))⟩]

private def edges1757 : List (code1757.Vertex × code1757.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1757.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1757.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1757.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1757.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1757.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1757.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1757.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1757.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1757.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1757.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1757.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1757.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1757.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1757.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1757.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1757.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1757.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1757.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1757.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1757.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1757.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1757.extra 4))⟩, Sum.inl 3)]

private theorem increasing1757 : MostafaCompact.increasing (vertices1757.toList.map (vertexKey code1757)) = true := Eq.refl true

private theorem verticesChecked1757 : (letI := codeOrder code1757; vertexVector code1757.Vertex) = vertices1757 :=
  vertexVector_of_increasing code1757 vertices1757 increasing1757

private theorem edgesChecked1757 : ((orderedEdges code1757) == edges1757) = true := Eq.refl true

private theorem adjRaw1757 : ((predecessorsFrom code1757 vertices1757 edges1757).toList == adj1757.toList) = true := Eq.refl true

private theorem adjChecked1757 : (letI := codeOrder code1757; indexedPredecessors code1757.graph) = adj1757 := by
  rw [← predecessorsFrom_eq, verticesChecked1757, beq_iff_eq.mp edgesChecked1757]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1757)

private theorem serial1757 : serialCode code1757 = [20, 289, 308, 560, 562] := Eq.refl [20, 289, 308, 560, 562]

private theorem decoded1757 : decodeKey 4 [20, 289, 308, 560, 562] = some code1757 := by
  rw [← serial1757]
  exact decodeKey_serial code1757 (by decide) (by decide +kernel)

private def code1758 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 4, 1, 1].get⟩

private def adj1758 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 13, 14], [2, 4], [12, 13, 14], [3, 11], [2, 9], [8, 10], [9, 12], [2, 7], [6, 10], [4, 6], [4, 6]]

private def witness1758 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (9, 2), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (9, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (8, 2), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (8, 1), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (7, 2), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1), (3, 1), (4, 1), (4, 2), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 2), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 2), (2, 1), (2, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 2), (3, 2), (0, 1), (6, 2), (4, 1), (3, 1), (2, 1), (5, 2), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 2), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (4, 2), (4, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (4, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (3, 2), (4, 2), (1, 1), (6, 1), (3, 1), (2, 1), (1, 1), (5, 1), (0, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (1, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (2, 1), (0, 1), (2, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (1, 1), (5, 1), (4, 1), (4, 1), (3, 1), (4, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled1758 : Vector Nat 15 := #v[0, 26, 104, 48, 49, 56, 19, 66, 42, 32, 24, 80, 16, 11, 11]

private theorem bfs1758 : bfsCheck 15 (adjData adj1758) (witnessData witness1758) = true := Eq.refl true

private theorem scores1758 : scoresCheck 15 2 (witnessData witness1758) scaled1758.toList = true := Eq.refl true

private theorem margin1758 : marginCheck 15 (adjData adj1758) scaled1758.toList = true := Eq.refl true

private def vertices1758 : Vector code1758.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1758.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1758.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1758.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1758.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1758.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1758.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1758.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1758.extra 0))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1758.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1758.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1758.extra 4))⟩]

private def edges1758 : List (code1758.Vertex × code1758.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1758.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1758.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1758.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1758.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1758.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1758.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1758.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1758.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1758.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1758.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1758.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1758.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1758.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1758.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1758.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1758.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1758.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1758.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1758.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1758.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1758.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1758.extra 4))⟩, Sum.inl 3)]

private theorem increasing1758 : MostafaCompact.increasing (vertices1758.toList.map (vertexKey code1758)) = true := Eq.refl true

private theorem verticesChecked1758 : (letI := codeOrder code1758; vertexVector code1758.Vertex) = vertices1758 :=
  vertexVector_of_increasing code1758 vertices1758 increasing1758

private theorem edgesChecked1758 : ((orderedEdges code1758) == edges1758) = true := Eq.refl true

private theorem adjRaw1758 : ((predecessorsFrom code1758 vertices1758 edges1758).toList == adj1758.toList) = true := Eq.refl true

private theorem adjChecked1758 : (letI := codeOrder code1758; indexedPredecessors code1758.graph) = adj1758 := by
  rw [← predecessorsFrom_eq, verticesChecked1758, beq_iff_eq.mp edgesChecked1758]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1758)

private theorem serial1758 : serialCode code1758 = [20, 289, 308, 561, 561] := Eq.refl [20, 289, 308, 561, 561]

private theorem decoded1758 : decodeKey 4 [20, 289, 308, 561, 561] = some code1758 := by
  rw [← serial1758]
  exact decodeKey_serial code1758 (by decide) (by decide +kernel)

private def code1759 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 2, 2, 0, 3].get⟩

private def adj1759 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 9, 11], [1, 8], [6, 7, 12], [2, 7], [4, 10, 14], [4, 5], [3, 11], [2, 10], [6, 9], [2, 8], [4, 13], [12, 14], [6, 13]]

private def witness1759 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (8, 1), (6, 1), (8, 1), (7, 1), (3, 1), (6, 1), (7, 1), (4, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (7, 1), (5, 1), (7, 1), (6, 1), (2, 1), (5, 1), (6, 1), (3, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (6, 1), (4, 1), (6, 1), (5, 1), (1, 1), (4, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (0, 1), (2, 1), (1, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 1), (1, 1), (3, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (1, 1), (3, 1), (2, 1), (2, 1), (6, 1), (4, 1), (3, 1), (5, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (2, 1), (4, 1), (2, 1), (3, 1), (7, 2), (4, 1), (3, 1), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1759 : Vector Nat 15 := #v[0, 26, 96, 48, 42, 44, 42, 40, 66, 44, 40, 80, 12, 2, 12]

private theorem bfs1759 : bfsCheck 15 (adjData adj1759) (witnessData witness1759) = true := Eq.refl true

private theorem scores1759 : scoresCheck 15 2 (witnessData witness1759) scaled1759.toList = true := Eq.refl true

private theorem margin1759 : marginCheck 15 (adjData adj1759) scaled1759.toList = true := Eq.refl true

private def vertices1759 : Vector code1759.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1759.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1759.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1759.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1759.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1759.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1759.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1759.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1759.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1759.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1759.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1759.extra 4))⟩]

private def edges1759 : List (code1759.Vertex × code1759.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1759.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1759.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1759.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1759.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1759.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1759.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1759.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1759.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1759.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1759.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1759.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1759.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1759.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1759.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1759.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1759.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1759.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1759.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1759.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1759.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1759.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1759.extra 4))⟩, Sum.inl 3)]

private theorem increasing1759 : MostafaCompact.increasing (vertices1759.toList.map (vertexKey code1759)) = true := Eq.refl true

private theorem verticesChecked1759 : (letI := codeOrder code1759; vertexVector code1759.Vertex) = vertices1759 :=
  vertexVector_of_increasing code1759 vertices1759 increasing1759

private theorem edgesChecked1759 : ((orderedEdges code1759) == edges1759) = true := Eq.refl true

private theorem adjRaw1759 : ((predecessorsFrom code1759 vertices1759 edges1759).toList == adj1759.toList) = true := Eq.refl true

private theorem adjChecked1759 : (letI := codeOrder code1759; indexedPredecessors code1759.graph) = adj1759 := by
  rw [← predecessorsFrom_eq, verticesChecked1759, beq_iff_eq.mp edgesChecked1759]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1759)

private theorem serial1759 : serialCode code1759 = [20, 290, 306, 560, 563] := Eq.refl [20, 290, 306, 560, 563]

private theorem decoded1759 : decodeKey 4 [20, 290, 306, 560, 563] = some code1759 := by
  rw [← serial1759]
  exact decodeKey_serial code1759 (by decide) (by decide +kernel)

private def code1760 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 2, 2, 1, 2].get⟩

private def adj1760 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 9, 11], [1, 8], [7, 12, 13], [2, 7], [10, 12, 14], [4, 5], [3, 11], [2, 10], [6, 9], [2, 8], [4, 6], [4, 14], [6, 13]]

private def witness1760 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (8, 1), (6, 1), (8, 1), (7, 1), (3, 1), (6, 1), (7, 1), (4, 1), (9, 2), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (7, 1), (5, 1), (7, 1), (6, 1), (2, 1), (5, 1), (6, 1), (3, 1), (8, 2), (8, 1), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (6, 1), (4, 1), (6, 1), (5, 1), (1, 1), (4, 1), (5, 1), (2, 1), (7, 2), (7, 1), (7, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (0, 1), (2, 1), (2, 1), (1, 1), (5, 1), (4, 2), (3, 1), (4, 1), (1, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (4, 2), (0, 1), (3, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (3, 1), (0, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 2), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (4, 2), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 2), (5, 1), (5, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (1, 1), (3, 1), (1, 1), (2, 1), (6, 2), (3, 1), (2, 1), (5, 2), (0, 1), (2, 1), (2, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (1, 1), (3, 1), (2, 1), (2, 1), (6, 1), (4, 1), (3, 1), (5, 1), (2, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (3, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1760 : Vector Nat 15 := #v[0, 26, 99, 48, 36, 46, 36, 40, 66, 46, 40, 80, 9, 6, 6]

private theorem bfs1760 : bfsCheck 15 (adjData adj1760) (witnessData witness1760) = true := Eq.refl true

private theorem scores1760 : scoresCheck 15 2 (witnessData witness1760) scaled1760.toList = true := Eq.refl true

private theorem margin1760 : marginCheck 15 (adjData adj1760) scaled1760.toList = true := Eq.refl true

private def vertices1760 : Vector code1760.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1760.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1760.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1760.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1760.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1760.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1760.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1760.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1760.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1760.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1760.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1760.extra 4))⟩]

private def edges1760 : List (code1760.Vertex × code1760.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1760.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1760.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1760.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1760.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1760.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1760.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1760.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1760.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1760.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1760.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1760.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1760.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1760.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1760.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1760.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1760.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1760.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1760.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1760.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1760.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1760.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1760.extra 4))⟩, Sum.inl 3)]

private theorem increasing1760 : MostafaCompact.increasing (vertices1760.toList.map (vertexKey code1760)) = true := Eq.refl true

private theorem verticesChecked1760 : (letI := codeOrder code1760; vertexVector code1760.Vertex) = vertices1760 :=
  vertexVector_of_increasing code1760 vertices1760 increasing1760

private theorem edgesChecked1760 : ((orderedEdges code1760) == edges1760) = true := Eq.refl true

private theorem adjRaw1760 : ((predecessorsFrom code1760 vertices1760 edges1760).toList == adj1760.toList) = true := Eq.refl true

private theorem adjChecked1760 : (letI := codeOrder code1760; indexedPredecessors code1760.graph) = adj1760 := by
  rw [← predecessorsFrom_eq, verticesChecked1760, beq_iff_eq.mp edgesChecked1760]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1760)

private theorem serial1760 : serialCode code1760 = [20, 290, 306, 561, 562] := Eq.refl [20, 290, 306, 561, 562]

private theorem decoded1760 : decodeKey 4 [20, 290, 306, 561, 562] = some code1760 := by
  rw [← serial1760]
  exact decodeKey_serial code1760 (by decide) (by decide +kernel)

private def code1761 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 2, 3, 0, 2].get⟩

private def adj1761 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 9, 12], [1, 8], [6, 7, 13], [2, 7], [4, 11, 14], [4, 5], [3, 12], [2, 10], [9, 11], [6, 10], [2, 8], [4, 14], [6, 13]]

private def witness1761 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (8, 1), (6, 1), (9, 2), (7, 1), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (9, 1), (10, 3)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (7, 1), (5, 1), (8, 2), (6, 1), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (8, 1), (9, 3)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 3)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (6, 1), (4, 1), (7, 2), (5, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (7, 1), (8, 3)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (0, 1), (2, 1), (1, 1), (1, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (1, 1), (3, 1), (0, 1), (2, 1), (6, 2), (3, 1), (2, 1), (1, 1), (5, 2), (2, 2), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 2), (4, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (6, 1), (7, 3)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 3), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (3, 1), (2, 1), (4, 2), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (4, 2), (1, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (5, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (5, 1), (6, 3)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (1, 1), (3, 1), (2, 2), (2, 1), (6, 1), (5, 3), (4, 2), (3, 2), (5, 1), (0, 1), (1, 1)], #v[(10, 3), (9, 3), (5, 3), (8, 3), (2, 2), (4, 2), (1, 1), (3, 2), (7, 3), (4, 1), (3, 1), (2, 1), (6, 3), (1, 1), (0, 1)]]

private def scaled1761 : Vector Nat 15 := #v[0, 78, 299, 144, 139, 164, 94, 146, 198, 114, 94, 76, 240, 21, 11]

private theorem bfs1761 : bfsCheck 15 (adjData adj1761) (witnessData witness1761) = true := Eq.refl true

private theorem scores1761 : scoresCheck 15 6 (witnessData witness1761) scaled1761.toList = true := Eq.refl true

private theorem margin1761 : marginCheck 15 (adjData adj1761) scaled1761.toList = true := Eq.refl true

private def vertices1761 : Vector code1761.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1761.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1761.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1761.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1761.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1761.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1761.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1761.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1761.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1761.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1761.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1761.extra 4))⟩]

private def edges1761 : List (code1761.Vertex × code1761.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1761.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1761.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1761.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1761.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1761.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1761.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1761.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1761.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1761.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1761.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1761.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1761.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1761.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1761.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1761.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1761.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1761.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1761.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1761.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1761.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1761.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1761.extra 4))⟩, Sum.inl 3)]

private theorem increasing1761 : MostafaCompact.increasing (vertices1761.toList.map (vertexKey code1761)) = true := Eq.refl true

private theorem verticesChecked1761 : (letI := codeOrder code1761; vertexVector code1761.Vertex) = vertices1761 :=
  vertexVector_of_increasing code1761 vertices1761 increasing1761

private theorem edgesChecked1761 : ((orderedEdges code1761) == edges1761) = true := Eq.refl true

private theorem adjRaw1761 : ((predecessorsFrom code1761 vertices1761 edges1761).toList == adj1761.toList) = true := Eq.refl true

private theorem adjChecked1761 : (letI := codeOrder code1761; indexedPredecessors code1761.graph) = adj1761 := by
  rw [← predecessorsFrom_eq, verticesChecked1761, beq_iff_eq.mp edgesChecked1761]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1761)

private theorem serial1761 : serialCode code1761 = [20, 290, 307, 560, 562] := Eq.refl [20, 290, 307, 560, 562]

private theorem decoded1761 : decodeKey 4 [20, 290, 307, 560, 562] = some code1761 := by
  rw [← serial1761]
  exact decodeKey_serial code1761 (by decide) (by decide +kernel)

private def code1762 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 2, 3, 1, 1].get⟩

private def adj1762 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 9, 12], [1, 8], [7, 13, 14], [2, 7], [11, 13, 14], [4, 5], [3, 12], [2, 10], [9, 11], [6, 10], [2, 8], [4, 6], [4, 6]]

private def witness1762 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (8, 1), (6, 1), (9, 1), (7, 1), (3, 1), (6, 1), (7, 1), (8, 1), (4, 1), (9, 1), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (7, 1), (5, 1), (8, 1), (6, 1), (2, 1), (5, 1), (6, 1), (7, 1), (3, 1), (8, 1), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (6, 1), (4, 1), (7, 1), (5, 1), (1, 1), (4, 1), (5, 1), (6, 1), (2, 1), (7, 1), (7, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (0, 1), (2, 1), (2, 2), (1, 1), (5, 1), (4, 1), (4, 2), (3, 2), (4, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 2), (4, 2), (0, 1), (3, 2), (6, 1), (3, 1), (2, 1), (1, 1), (5, 1), (1, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (3, 2), (0, 1), (4, 1), (3, 1), (4, 1), (4, 2), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 1), (1, 1), (6, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 2), (4, 1), (1, 1), (4, 2), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (0, 1), (5, 1), (5, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (1, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (5, 1), (0, 1), (2, 2)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (1, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (5, 1), (2, 2), (0, 1)]]

private def scaled1762 : Vector Nat 15 := #v[0, 26, 102, 48, 39, 54, 19, 46, 66, 42, 34, 26, 80, 6, 6]

private theorem bfs1762 : bfsCheck 15 (adjData adj1762) (witnessData witness1762) = true := Eq.refl true

private theorem scores1762 : scoresCheck 15 2 (witnessData witness1762) scaled1762.toList = true := Eq.refl true

private theorem margin1762 : marginCheck 15 (adjData adj1762) scaled1762.toList = true := Eq.refl true

private def vertices1762 : Vector code1762.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1762.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1762.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1762.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1762.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1762.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1762.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1762.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1762.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1762.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1762.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1762.extra 4))⟩]

private def edges1762 : List (code1762.Vertex × code1762.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1762.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1762.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1762.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1762.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1762.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1762.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1762.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1762.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1762.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1762.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1762.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1762.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1762.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1762.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1762.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1762.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1762.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1762.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1762.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1762.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1762.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1762.extra 4))⟩, Sum.inl 3)]

private theorem increasing1762 : MostafaCompact.increasing (vertices1762.toList.map (vertexKey code1762)) = true := Eq.refl true

private theorem verticesChecked1762 : (letI := codeOrder code1762; vertexVector code1762.Vertex) = vertices1762 :=
  vertexVector_of_increasing code1762 vertices1762 increasing1762

private theorem edgesChecked1762 : ((orderedEdges code1762) == edges1762) = true := Eq.refl true

private theorem adjRaw1762 : ((predecessorsFrom code1762 vertices1762 edges1762).toList == adj1762.toList) = true := Eq.refl true

private theorem adjChecked1762 : (letI := codeOrder code1762; indexedPredecessors code1762.graph) = adj1762 := by
  rw [← predecessorsFrom_eq, verticesChecked1762, beq_iff_eq.mp edgesChecked1762]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1762)

private theorem serial1762 : serialCode code1762 = [20, 290, 307, 561, 561] := Eq.refl [20, 290, 307, 561, 561]

private theorem decoded1762 : decodeKey 4 [20, 290, 307, 561, 561] = some code1762 := by
  rw [← serial1762]
  exact decodeKey_serial code1762 (by decide) (by decide +kernel)

private def code1763 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 0, 6].get⟩

private def adj1763 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 5, 8], [1, 6], [2, 5, 9], [2, 4, 14], [3, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1763 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (5, 1), (8, 1), (9, 1), (10, 1), (10, 1), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (4, 1), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (3, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (3, 1), (4, 2), (7, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (4, 2), (3, 1), (7, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (3, 1), (2, 1), (6, 1), (5, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1763 : Vector Nat 15 := #v[0, 26, 96, 48, 51, 51, 66, 80, 90, 37, 23, 9, 9, 23, 37]

private theorem bfs1763 : bfsCheck 15 (adjData adj1763) (witnessData witness1763) = true := Eq.refl true

private theorem scores1763 : scoresCheck 15 2 (witnessData witness1763) scaled1763.toList = true := Eq.refl true

private theorem margin1763 : marginCheck 15 (adjData adj1763) scaled1763.toList = true := Eq.refl true

private def vertices1763 : Vector code1763.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1763.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1763.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1763.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1763.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1763.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1763.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1763.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1763.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1763.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1763.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1763.extra 4))⟩]

private def edges1763 : List (code1763.Vertex × code1763.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1763.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1763.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1763.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1763.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1763.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code1763.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1763.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code1763.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1763.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code1763.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1763.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1763.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1763.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1763.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1763.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1763.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1763.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1763.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1763.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1763.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1763.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1763.extra 4))⟩, Sum.inl 3)]

private theorem increasing1763 : MostafaCompact.increasing (vertices1763.toList.map (vertexKey code1763)) = true := Eq.refl true

private theorem verticesChecked1763 : (letI := codeOrder code1763; vertexVector code1763.Vertex) = vertices1763 :=
  vertexVector_of_increasing code1763 vertices1763 increasing1763

private theorem edgesChecked1763 : ((orderedEdges code1763) == edges1763) = true := Eq.refl true

private theorem adjRaw1763 : ((predecessorsFrom code1763 vertices1763 edges1763).toList == adj1763.toList) = true := Eq.refl true

private theorem adjChecked1763 : (letI := codeOrder code1763; indexedPredecessors code1763.graph) = adj1763 := by
  rw [← predecessorsFrom_eq, verticesChecked1763, beq_iff_eq.mp edgesChecked1763]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1763)

private theorem serial1763 : serialCode code1763 = [21, 288, 304, 560, 566] := Eq.refl [21, 288, 304, 560, 566]

private theorem decoded1763 : decodeKey 4 [21, 288, 304, 560, 566] = some code1763 := by
  rw [← serial1763]
  exact decodeKey_serial code1763 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1752).take 12 = [[20, 289, 306, 560, 564], [20, 289, 306, 561, 563], [20, 289, 306, 562, 562], [20, 289, 307, 560, 563], [20, 289, 307, 561, 562], [20, 289, 308, 560, 562], [20, 289, 308, 561, 561], [20, 290, 306, 560, 563], [20, 290, 306, 561, 562], [20, 290, 307, 560, 562], [20, 290, 307, 561, 561], [21, 288, 304, 560, 566]] :=
  Eq.refl [[20, 289, 306, 560, 564], [20, 289, 306, 561, 563], [20, 289, 306, 562, 562], [20, 289, 307, 560, 563], [20, 289, 307, 561, 562], [20, 289, 308, 560, 562], [20, 289, 308, 561, 561], [20, 290, 306, 560, 563], [20, 290, 306, 561, 562], [20, 290, 307, 560, 562], [20, 290, 307, 561, 561], [21, 288, 304, 560, 566]]

theorem slice1752 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1752 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1752 (MostafaFinal.strict_of_compact code1752 adj1752 witness1752
    scaled1752 6 adjChecked1752.symm bfs1752 scores1752 margin1752)
  (scoresOn_cons decoded1753 (MostafaFinal.strict_of_compact code1753 adj1753 witness1753
    scaled1753 2 adjChecked1753.symm bfs1753 scores1753 margin1753)
  (scoresOn_cons decoded1754 (MostafaFinal.strict_of_compact code1754 adj1754 witness1754
    scaled1754 6 adjChecked1754.symm bfs1754 scores1754 margin1754)
  (scoresOn_cons decoded1755 (MostafaFinal.strict_of_compact code1755 adj1755 witness1755
    scaled1755 2 adjChecked1755.symm bfs1755 scores1755 margin1755)
  (scoresOn_cons decoded1756 (MostafaFinal.strict_of_compact code1756 adj1756 witness1756
    scaled1756 2 adjChecked1756.symm bfs1756 scores1756 margin1756)
  (scoresOn_cons decoded1757 (MostafaFinal.strict_of_compact code1757 adj1757 witness1757
    scaled1757 6 adjChecked1757.symm bfs1757 scores1757 margin1757)
  (scoresOn_cons decoded1758 (MostafaFinal.strict_of_compact code1758 adj1758 witness1758
    scaled1758 2 adjChecked1758.symm bfs1758 scores1758 margin1758)
  (scoresOn_cons decoded1759 (MostafaFinal.strict_of_compact code1759 adj1759 witness1759
    scaled1759 2 adjChecked1759.symm bfs1759 scores1759 margin1759)
  (scoresOn_cons decoded1760 (MostafaFinal.strict_of_compact code1760 adj1760 witness1760
    scaled1760 2 adjChecked1760.symm bfs1760 scores1760 margin1760)
  (scoresOn_cons decoded1761 (MostafaFinal.strict_of_compact code1761 adj1761 witness1761
    scaled1761 6 adjChecked1761.symm bfs1761 scores1761 margin1761)
  (scoresOn_cons decoded1762 (MostafaFinal.strict_of_compact code1762 adj1762 witness1762
    scaled1762 2 adjChecked1762.symm bfs1762 scores1762 margin1762)
  (scoresOn_cons decoded1763 (MostafaFinal.strict_of_compact code1763 adj1763 witness1763
    scaled1763 2 adjChecked1763.symm bfs1763 scores1763 margin1763)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1752N12
