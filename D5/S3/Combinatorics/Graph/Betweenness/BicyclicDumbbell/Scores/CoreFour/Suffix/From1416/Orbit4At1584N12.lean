/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1584N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1584 through 1595. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1584N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1584 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 0, 7].get⟩

private def adj1584 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 8], [2, 3], [3, 7, 14], [2, 7], [5, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1584 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1584 : Vector Nat 15 := #v[0, 26, 55, 77, 46, 65, 19, 26, 44, 32, 20, 12, 16, 28, 40]

private theorem bfs1584 : bfsCheck 15 (adjData adj1584) (witnessData witness1584) = true := Eq.refl true

private theorem scores1584 : scoresCheck 15 2 (witnessData witness1584) scaled1584.toList = true := Eq.refl true

private theorem margin1584 : marginCheck 15 (adjData adj1584) scaled1584.toList = true := Eq.refl true

private def vertices1584 : Vector code1584.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1584.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1584.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1584.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1584.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1584.extra 4))⟩]

private def edges1584 : List (code1584.Vertex × code1584.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1584.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1584.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1584.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1584.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1584.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1584.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1584.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1584.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1584.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1584.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1584.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1584.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1584.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1584.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1584.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1584.extra 4))⟩, Sum.inl 3)]

private theorem increasing1584 : MostafaCompact.increasing (vertices1584.toList.map (vertexKey code1584)) = true := Eq.refl true

private theorem verticesChecked1584 : (letI := codeOrder code1584; vertexVector code1584.Vertex) = vertices1584 :=
  vertexVector_of_increasing code1584 vertices1584 increasing1584

private theorem edgesChecked1584 : ((orderedEdges code1584) == edges1584) = true := Eq.refl true

private theorem adjRaw1584 : ((predecessorsFrom code1584 vertices1584 edges1584).toList == adj1584.toList) = true := Eq.refl true

private theorem adjChecked1584 : (letI := codeOrder code1584; indexedPredecessors code1584.graph) = adj1584 := by
  rw [← predecessorsFrom_eq, verticesChecked1584, beq_iff_eq.mp edgesChecked1584]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1584)

private theorem serial1584 : serialCode code1584 = [17, 289, 306, 560, 567] := Eq.refl [17, 289, 306, 560, 567]

private theorem decoded1584 : decodeKey 4 [17, 289, 306, 560, 567] = some code1584 := by
  rw [← serial1584]
  exact decodeKey_serial code1584 (by decide) (by decide +kernel)

private def code1585 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 1, 6].get⟩

private def adj1585 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 9], [2, 3], [7, 8, 14], [2, 7], [5, 6], [3, 5], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1585 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1585 : Vector Nat 15 := #v[0, 26, 59, 64, 40, 56, 29, 32, 24, 38, 26, 17, 15, 22, 34]

private theorem bfs1585 : bfsCheck 15 (adjData adj1585) (witnessData witness1585) = true := Eq.refl true

private theorem scores1585 : scoresCheck 15 2 (witnessData witness1585) scaled1585.toList = true := Eq.refl true

private theorem margin1585 : marginCheck 15 (adjData adj1585) scaled1585.toList = true := Eq.refl true

private def vertices1585 : Vector code1585.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1585.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1585.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1585.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1585.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1585.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1585.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1585.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1585.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1585.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1585.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1585.extra 4))⟩]

private def edges1585 : List (code1585.Vertex × code1585.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1585.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1585.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1585.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1585.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1585.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1585.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1585.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1585.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1585.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1585.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1585.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1585.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1585.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1585.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1585.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1585.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1585.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1585.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1585.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1585.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1585.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1585.extra 4))⟩, Sum.inl 3)]

private theorem increasing1585 : MostafaCompact.increasing (vertices1585.toList.map (vertexKey code1585)) = true := Eq.refl true

private theorem verticesChecked1585 : (letI := codeOrder code1585; vertexVector code1585.Vertex) = vertices1585 :=
  vertexVector_of_increasing code1585 vertices1585 increasing1585

private theorem edgesChecked1585 : ((orderedEdges code1585) == edges1585) = true := Eq.refl true

private theorem adjRaw1585 : ((predecessorsFrom code1585 vertices1585 edges1585).toList == adj1585.toList) = true := Eq.refl true

private theorem adjChecked1585 : (letI := codeOrder code1585; indexedPredecessors code1585.graph) = adj1585 := by
  rw [← predecessorsFrom_eq, verticesChecked1585, beq_iff_eq.mp edgesChecked1585]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1585)

private theorem serial1585 : serialCode code1585 = [17, 289, 306, 561, 566] := Eq.refl [17, 289, 306, 561, 566]

private theorem decoded1585 : decodeKey 4 [17, 289, 306, 561, 566] = some code1585 := by
  rw [← serial1585]
  exact decodeKey_serial code1585 (by decide) (by decide +kernel)

private def code1586 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 2, 5].get⟩

private def adj1586 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 10], [2, 3], [7, 9, 14], [2, 7], [5, 6], [3, 9], [5, 8], [3, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1586 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1586 : Vector Nat 15 := #v[0, 26, 63, 60, 42, 52, 33, 34, 21, 19, 32, 22, 16, 18, 28]

private theorem bfs1586 : bfsCheck 15 (adjData adj1586) (witnessData witness1586) = true := Eq.refl true

private theorem scores1586 : scoresCheck 15 2 (witnessData witness1586) scaled1586.toList = true := Eq.refl true

private theorem margin1586 : marginCheck 15 (adjData adj1586) scaled1586.toList = true := Eq.refl true

private def vertices1586 : Vector code1586.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1586.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1586.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1586.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1586.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1586.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1586.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1586.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1586.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1586.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1586.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1586.extra 4))⟩]

private def edges1586 : List (code1586.Vertex × code1586.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1586.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1586.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1586.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1586.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1586.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1586.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1586.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1586.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1586.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1586.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1586.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1586.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1586.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1586.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1586.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1586.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1586.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1586.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1586.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1586.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1586.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1586.extra 4))⟩, Sum.inl 3)]

private theorem increasing1586 : MostafaCompact.increasing (vertices1586.toList.map (vertexKey code1586)) = true := Eq.refl true

private theorem verticesChecked1586 : (letI := codeOrder code1586; vertexVector code1586.Vertex) = vertices1586 :=
  vertexVector_of_increasing code1586 vertices1586 increasing1586

private theorem edgesChecked1586 : ((orderedEdges code1586) == edges1586) = true := Eq.refl true

private theorem adjRaw1586 : ((predecessorsFrom code1586 vertices1586 edges1586).toList == adj1586.toList) = true := Eq.refl true

private theorem adjChecked1586 : (letI := codeOrder code1586; indexedPredecessors code1586.graph) = adj1586 := by
  rw [← predecessorsFrom_eq, verticesChecked1586, beq_iff_eq.mp edgesChecked1586]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1586)

private theorem serial1586 : serialCode code1586 = [17, 289, 306, 562, 565] := Eq.refl [17, 289, 306, 562, 565]

private theorem decoded1586 : decodeKey 4 [17, 289, 306, 562, 565] = some code1586 := by
  rw [← serial1586]
  exact decodeKey_serial code1586 (by decide) (by decide +kernel)

private def code1587 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 2, 3, 4].get⟩

private def adj1587 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 11], [2, 3], [7, 10, 14], [2, 7], [5, 6], [3, 9], [8, 10], [5, 9], [3, 12], [11, 13], [12, 14], [5, 13]]

private def witness1587 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1587 : Vector Nat 15 := #v[0, 26, 65, 58, 43, 50, 35, 35, 22, 16, 18, 27, 19, 17, 23]

private theorem bfs1587 : bfsCheck 15 (adjData adj1587) (witnessData witness1587) = true := Eq.refl true

private theorem scores1587 : scoresCheck 15 2 (witnessData witness1587) scaled1587.toList = true := Eq.refl true

private theorem margin1587 : marginCheck 15 (adjData adj1587) scaled1587.toList = true := Eq.refl true

private def vertices1587 : Vector code1587.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1587.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1587.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1587.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1587.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1587.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1587.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1587.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1587.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1587.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1587.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1587.extra 4))⟩]

private def edges1587 : List (code1587.Vertex × code1587.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1587.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1587.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1587.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1587.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1587.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1587.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1587.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1587.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1587.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1587.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1587.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1587.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1587.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1587.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1587.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1587.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1587.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1587.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1587.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1587.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1587.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1587.extra 4))⟩, Sum.inl 3)]

private theorem increasing1587 : MostafaCompact.increasing (vertices1587.toList.map (vertexKey code1587)) = true := Eq.refl true

private theorem verticesChecked1587 : (letI := codeOrder code1587; vertexVector code1587.Vertex) = vertices1587 :=
  vertexVector_of_increasing code1587 vertices1587 increasing1587

private theorem edgesChecked1587 : ((orderedEdges code1587) == edges1587) = true := Eq.refl true

private theorem adjRaw1587 : ((predecessorsFrom code1587 vertices1587 edges1587).toList == adj1587.toList) = true := Eq.refl true

private theorem adjChecked1587 : (letI := codeOrder code1587; indexedPredecessors code1587.graph) = adj1587 := by
  rw [← predecessorsFrom_eq, verticesChecked1587, beq_iff_eq.mp edgesChecked1587]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1587)

private theorem serial1587 : serialCode code1587 = [17, 289, 306, 563, 564] := Eq.refl [17, 289, 306, 563, 564]

private theorem decoded1587 : decodeKey 4 [17, 289, 306, 563, 564] = some code1587 := by
  rw [← serial1587]
  exact decodeKey_serial code1587 (by decide) (by decide +kernel)

private def code1588 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 0, 6].get⟩

private def adj1588 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 9], [2, 3], [3, 8, 14], [2, 7], [6, 8], [5, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1588 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (6, 1), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1588 : Vector Nat 15 := #v[0, 26, 60, 83, 56, 65, 14, 16, 24, 39, 25, 13, 11, 21, 35]

private theorem bfs1588 : bfsCheck 15 (adjData adj1588) (witnessData witness1588) = true := Eq.refl true

private theorem scores1588 : scoresCheck 15 2 (witnessData witness1588) scaled1588.toList = true := Eq.refl true

private theorem margin1588 : marginCheck 15 (adjData adj1588) scaled1588.toList = true := Eq.refl true

private def vertices1588 : Vector code1588.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1588.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1588.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1588.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1588.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1588.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1588.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1588.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1588.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1588.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1588.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1588.extra 4))⟩]

private def edges1588 : List (code1588.Vertex × code1588.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1588.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1588.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1588.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1588.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1588.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1588.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1588.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1588.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1588.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1588.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1588.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1588.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1588.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1588.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1588.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1588.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1588.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1588.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1588.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1588.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1588.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1588.extra 4))⟩, Sum.inl 3)]

private theorem increasing1588 : MostafaCompact.increasing (vertices1588.toList.map (vertexKey code1588)) = true := Eq.refl true

private theorem verticesChecked1588 : (letI := codeOrder code1588; vertexVector code1588.Vertex) = vertices1588 :=
  vertexVector_of_increasing code1588 vertices1588 increasing1588

private theorem edgesChecked1588 : ((orderedEdges code1588) == edges1588) = true := Eq.refl true

private theorem adjRaw1588 : ((predecessorsFrom code1588 vertices1588 edges1588).toList == adj1588.toList) = true := Eq.refl true

private theorem adjChecked1588 : (letI := codeOrder code1588; indexedPredecessors code1588.graph) = adj1588 := by
  rw [← predecessorsFrom_eq, verticesChecked1588, beq_iff_eq.mp edgesChecked1588]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1588)

private theorem serial1588 : serialCode code1588 = [17, 289, 307, 560, 566] := Eq.refl [17, 289, 307, 560, 566]

private theorem decoded1588 : decodeKey 4 [17, 289, 307, 560, 566] = some code1588 := by
  rw [← serial1588]
  exact decodeKey_serial code1588 (by decide) (by decide +kernel)

private def code1589 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 1, 5].get⟩

private def adj1589 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 10], [2, 3], [8, 9, 14], [2, 7], [6, 8], [5, 7], [3, 5], [3, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1589 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 3), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 3), (7, 3), (6, 3), (4, 2), (5, 2), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1589 : Vector Nat 15 := #v[0, 78, 191, 211, 152, 163, 77, 75, 88, 92, 100, 63, 41, 47, 80]

private theorem bfs1589 : bfsCheck 15 (adjData adj1589) (witnessData witness1589) = true := Eq.refl true

private theorem scores1589 : scoresCheck 15 6 (witnessData witness1589) scaled1589.toList = true := Eq.refl true

private theorem margin1589 : marginCheck 15 (adjData adj1589) scaled1589.toList = true := Eq.refl true

private def vertices1589 : Vector code1589.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1589.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1589.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1589.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1589.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1589.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1589.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1589.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1589.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1589.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1589.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1589.extra 4))⟩]

private def edges1589 : List (code1589.Vertex × code1589.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1589.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1589.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1589.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1589.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1589.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1589.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1589.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1589.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1589.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1589.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1589.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1589.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1589.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1589.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1589.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1589.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1589.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1589.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1589.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1589.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1589.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1589.extra 4))⟩, Sum.inl 3)]

private theorem increasing1589 : MostafaCompact.increasing (vertices1589.toList.map (vertexKey code1589)) = true := Eq.refl true

private theorem verticesChecked1589 : (letI := codeOrder code1589; vertexVector code1589.Vertex) = vertices1589 :=
  vertexVector_of_increasing code1589 vertices1589 increasing1589

private theorem edgesChecked1589 : ((orderedEdges code1589) == edges1589) = true := Eq.refl true

private theorem adjRaw1589 : ((predecessorsFrom code1589 vertices1589 edges1589).toList == adj1589.toList) = true := Eq.refl true

private theorem adjChecked1589 : (letI := codeOrder code1589; indexedPredecessors code1589.graph) = adj1589 := by
  rw [← predecessorsFrom_eq, verticesChecked1589, beq_iff_eq.mp edgesChecked1589]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1589)

private theorem serial1589 : serialCode code1589 = [17, 289, 307, 561, 565] := Eq.refl [17, 289, 307, 561, 565]

private theorem decoded1589 : decodeKey 4 [17, 289, 307, 561, 565] = some code1589 := by
  rw [← serial1589]
  exact decodeKey_serial code1589 (by decide) (by decide +kernel)

private def code1590 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 2, 4].get⟩

private def adj1590 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 11], [2, 3], [8, 10, 14], [2, 7], [6, 8], [5, 7], [3, 10], [5, 9], [3, 12], [11, 13], [12, 14], [5, 13]]

private def witness1590 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 2), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1590 : Vector Nat 15 := #v[0, 26, 66, 62, 48, 46, 32, 30, 32, 23, 19, 28, 19, 15, 20]

private theorem bfs1590 : bfsCheck 15 (adjData adj1590) (witnessData witness1590) = true := Eq.refl true

private theorem scores1590 : scoresCheck 15 2 (witnessData witness1590) scaled1590.toList = true := Eq.refl true

private theorem margin1590 : marginCheck 15 (adjData adj1590) scaled1590.toList = true := Eq.refl true

private def vertices1590 : Vector code1590.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1590.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1590.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1590.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1590.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1590.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1590.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1590.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1590.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1590.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1590.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1590.extra 4))⟩]

private def edges1590 : List (code1590.Vertex × code1590.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1590.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1590.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1590.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1590.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1590.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1590.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1590.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1590.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1590.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1590.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1590.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1590.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1590.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1590.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1590.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1590.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1590.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1590.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1590.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1590.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1590.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1590.extra 4))⟩, Sum.inl 3)]

private theorem increasing1590 : MostafaCompact.increasing (vertices1590.toList.map (vertexKey code1590)) = true := Eq.refl true

private theorem verticesChecked1590 : (letI := codeOrder code1590; vertexVector code1590.Vertex) = vertices1590 :=
  vertexVector_of_increasing code1590 vertices1590 increasing1590

private theorem edgesChecked1590 : ((orderedEdges code1590) == edges1590) = true := Eq.refl true

private theorem adjRaw1590 : ((predecessorsFrom code1590 vertices1590 edges1590).toList == adj1590.toList) = true := Eq.refl true

private theorem adjChecked1590 : (letI := codeOrder code1590; indexedPredecessors code1590.graph) = adj1590 := by
  rw [← predecessorsFrom_eq, verticesChecked1590, beq_iff_eq.mp edgesChecked1590]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1590)

private theorem serial1590 : serialCode code1590 = [17, 289, 307, 562, 564] := Eq.refl [17, 289, 307, 562, 564]

private theorem decoded1590 : decodeKey 4 [17, 289, 307, 562, 564] = some code1590 := by
  rw [← serial1590]
  exact decodeKey_serial code1590 (by decide) (by decide +kernel)

private def code1591 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 3, 3, 3].get⟩

private def adj1591 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 12], [2, 3], [8, 11, 14], [2, 7], [6, 8], [5, 7], [3, 10], [9, 11], [5, 10], [3, 13], [12, 14], [5, 13]]

private def witness1591 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 3), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (5, 3), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 2), (5, 3), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 3), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1591 : Vector Nat 15 := #v[0, 78, 202, 181, 146, 133, 100, 94, 98, 73, 55, 55, 73, 55, 55]

private theorem bfs1591 : bfsCheck 15 (adjData adj1591) (witnessData witness1591) = true := Eq.refl true

private theorem scores1591 : scoresCheck 15 6 (witnessData witness1591) scaled1591.toList = true := Eq.refl true

private theorem margin1591 : marginCheck 15 (adjData adj1591) scaled1591.toList = true := Eq.refl true

private def vertices1591 : Vector code1591.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1591.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1591.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1591.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1591.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1591.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1591.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1591.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1591.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1591.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1591.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1591.extra 4))⟩]

private def edges1591 : List (code1591.Vertex × code1591.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1591.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1591.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1591.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1591.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1591.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1591.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1591.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1591.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1591.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1591.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1591.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1591.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1591.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1591.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1591.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1591.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1591.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1591.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1591.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1591.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1591.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1591.extra 4))⟩, Sum.inl 3)]

private theorem increasing1591 : MostafaCompact.increasing (vertices1591.toList.map (vertexKey code1591)) = true := Eq.refl true

private theorem verticesChecked1591 : (letI := codeOrder code1591; vertexVector code1591.Vertex) = vertices1591 :=
  vertexVector_of_increasing code1591 vertices1591 increasing1591

private theorem edgesChecked1591 : ((orderedEdges code1591) == edges1591) = true := Eq.refl true

private theorem adjRaw1591 : ((predecessorsFrom code1591 vertices1591 edges1591).toList == adj1591.toList) = true := Eq.refl true

private theorem adjChecked1591 : (letI := codeOrder code1591; indexedPredecessors code1591.graph) = adj1591 := by
  rw [← predecessorsFrom_eq, verticesChecked1591, beq_iff_eq.mp edgesChecked1591]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1591)

private theorem serial1591 : serialCode code1591 = [17, 289, 307, 563, 563] := Eq.refl [17, 289, 307, 563, 563]

private theorem decoded1591 : decodeKey 4 [17, 289, 307, 563, 563] = some code1591 := by
  rw [← serial1591]
  exact decodeKey_serial code1591 (by decide) (by decide +kernel)

private def code1592 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 0, 5].get⟩

private def adj1592 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 10], [2, 3], [3, 9, 14], [2, 7], [6, 8], [7, 9], [5, 8], [3, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness1592 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1592 : Vector Nat 15 := #v[0, 26, 67, 81, 59, 65, 21, 17, 21, 29, 32, 16, 6, 12, 28]

private theorem bfs1592 : bfsCheck 15 (adjData adj1592) (witnessData witness1592) = true := Eq.refl true

private theorem scores1592 : scoresCheck 15 2 (witnessData witness1592) scaled1592.toList = true := Eq.refl true

private theorem margin1592 : marginCheck 15 (adjData adj1592) scaled1592.toList = true := Eq.refl true

private def vertices1592 : Vector code1592.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1592.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1592.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1592.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1592.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1592.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1592.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1592.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1592.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1592.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1592.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1592.extra 4))⟩]

private def edges1592 : List (code1592.Vertex × code1592.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1592.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1592.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1592.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1592.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1592.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1592.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1592.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1592.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1592.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1592.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1592.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1592.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1592.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1592.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1592.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1592.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1592.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1592.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1592.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1592.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1592.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1592.extra 4))⟩, Sum.inl 3)]

private theorem increasing1592 : MostafaCompact.increasing (vertices1592.toList.map (vertexKey code1592)) = true := Eq.refl true

private theorem verticesChecked1592 : (letI := codeOrder code1592; vertexVector code1592.Vertex) = vertices1592 :=
  vertexVector_of_increasing code1592 vertices1592 increasing1592

private theorem edgesChecked1592 : ((orderedEdges code1592) == edges1592) = true := Eq.refl true

private theorem adjRaw1592 : ((predecessorsFrom code1592 vertices1592 edges1592).toList == adj1592.toList) = true := Eq.refl true

private theorem adjChecked1592 : (letI := codeOrder code1592; indexedPredecessors code1592.graph) = adj1592 := by
  rw [← predecessorsFrom_eq, verticesChecked1592, beq_iff_eq.mp edgesChecked1592]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1592)

private theorem serial1592 : serialCode code1592 = [17, 289, 308, 560, 565] := Eq.refl [17, 289, 308, 560, 565]

private theorem decoded1592 : decodeKey 4 [17, 289, 308, 560, 565] = some code1592 := by
  rw [← serial1592]
  exact decodeKey_serial code1592 (by decide) (by decide +kernel)

private def code1593 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 1, 4].get⟩

private def adj1593 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 11], [2, 3], [9, 10, 14], [2, 7], [6, 8], [7, 9], [5, 8], [3, 5], [3, 12], [11, 13], [12, 14], [5, 13]]

private def witness1593 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1593 : Vector Nat 15 := #v[0, 26, 68, 70, 56, 50, 27, 23, 24, 28, 32, 26, 15, 11, 18]

private theorem bfs1593 : bfsCheck 15 (adjData adj1593) (witnessData witness1593) = true := Eq.refl true

private theorem scores1593 : scoresCheck 15 2 (witnessData witness1593) scaled1593.toList = true := Eq.refl true

private theorem margin1593 : marginCheck 15 (adjData adj1593) scaled1593.toList = true := Eq.refl true

private def vertices1593 : Vector code1593.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1593.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1593.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1593.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1593.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1593.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1593.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1593.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1593.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1593.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1593.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1593.extra 4))⟩]

private def edges1593 : List (code1593.Vertex × code1593.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1593.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1593.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1593.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1593.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1593.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1593.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1593.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1593.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1593.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1593.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1593.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1593.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1593.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1593.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1593.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1593.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1593.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1593.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1593.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1593.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1593.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1593.extra 4))⟩, Sum.inl 3)]

private theorem increasing1593 : MostafaCompact.increasing (vertices1593.toList.map (vertexKey code1593)) = true := Eq.refl true

private theorem verticesChecked1593 : (letI := codeOrder code1593; vertexVector code1593.Vertex) = vertices1593 :=
  vertexVector_of_increasing code1593 vertices1593 increasing1593

private theorem edgesChecked1593 : ((orderedEdges code1593) == edges1593) = true := Eq.refl true

private theorem adjRaw1593 : ((predecessorsFrom code1593 vertices1593 edges1593).toList == adj1593.toList) = true := Eq.refl true

private theorem adjChecked1593 : (letI := codeOrder code1593; indexedPredecessors code1593.graph) = adj1593 := by
  rw [← predecessorsFrom_eq, verticesChecked1593, beq_iff_eq.mp edgesChecked1593]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1593)

private theorem serial1593 : serialCode code1593 = [17, 289, 308, 561, 564] := Eq.refl [17, 289, 308, 561, 564]

private theorem decoded1593 : decodeKey 4 [17, 289, 308, 561, 564] = some code1593 := by
  rw [← serial1593]
  exact decodeKey_serial code1593 (by decide) (by decide +kernel)

private def code1594 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 2, 3].get⟩

private def adj1594 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 12], [2, 3], [9, 11, 14], [2, 7], [6, 8], [7, 9], [5, 8], [3, 11], [5, 10], [3, 13], [12, 14], [5, 13]]

private def witness1594 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (7, 2), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (6, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1594 : Vector Nat 15 := #v[0, 26, 70, 62, 54, 40, 32, 28, 28, 30, 24, 20, 24, 18, 16]

private theorem bfs1594 : bfsCheck 15 (adjData adj1594) (witnessData witness1594) = true := Eq.refl true

private theorem scores1594 : scoresCheck 15 2 (witnessData witness1594) scaled1594.toList = true := Eq.refl true

private theorem margin1594 : marginCheck 15 (adjData adj1594) scaled1594.toList = true := Eq.refl true

private def vertices1594 : Vector code1594.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1594.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1594.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1594.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1594.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1594.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1594.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1594.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1594.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1594.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1594.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1594.extra 4))⟩]

private def edges1594 : List (code1594.Vertex × code1594.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1594.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1594.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1594.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1594.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1594.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1594.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1594.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1594.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1594.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1594.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1594.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1594.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1594.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1594.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1594.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1594.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1594.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1594.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1594.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1594.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1594.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1594.extra 4))⟩, Sum.inl 3)]

private theorem increasing1594 : MostafaCompact.increasing (vertices1594.toList.map (vertexKey code1594)) = true := Eq.refl true

private theorem verticesChecked1594 : (letI := codeOrder code1594; vertexVector code1594.Vertex) = vertices1594 :=
  vertexVector_of_increasing code1594 vertices1594 increasing1594

private theorem edgesChecked1594 : ((orderedEdges code1594) == edges1594) = true := Eq.refl true

private theorem adjRaw1594 : ((predecessorsFrom code1594 vertices1594 edges1594).toList == adj1594.toList) = true := Eq.refl true

private theorem adjChecked1594 : (letI := codeOrder code1594; indexedPredecessors code1594.graph) = adj1594 := by
  rw [← predecessorsFrom_eq, verticesChecked1594, beq_iff_eq.mp edgesChecked1594]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1594)

private theorem serial1594 : serialCode code1594 = [17, 289, 308, 562, 563] := Eq.refl [17, 289, 308, 562, 563]

private theorem decoded1594 : decodeKey 4 [17, 289, 308, 562, 563] = some code1594 := by
  rw [← serial1594]
  exact decodeKey_serial code1594 (by decide) (by decide +kernel)

private def code1595 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 5, 0, 4].get⟩

private def adj1595 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 11], [2, 3], [3, 10, 14], [2, 7], [6, 8], [7, 9], [8, 10], [5, 9], [3, 12], [11, 13], [12, 14], [5, 13]]

private def witness1595 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1595 : Vector Nat 15 := #v[0, 26, 72, 77, 60, 63, 28, 20, 20, 24, 32, 24, 9, 7, 20]

private theorem bfs1595 : bfsCheck 15 (adjData adj1595) (witnessData witness1595) = true := Eq.refl true

private theorem scores1595 : scoresCheck 15 2 (witnessData witness1595) scaled1595.toList = true := Eq.refl true

private theorem margin1595 : marginCheck 15 (adjData adj1595) scaled1595.toList = true := Eq.refl true

private def vertices1595 : Vector code1595.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1595.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1595.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1595.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1595.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1595.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1595.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1595.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1595.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1595.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1595.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1595.extra 4))⟩]

private def edges1595 : List (code1595.Vertex × code1595.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1595.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1595.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1595.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1595.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1595.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1595.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1595.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1595.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1595.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1595.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1595.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1595.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1595.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1595.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1595.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1595.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1595.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1595.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1595.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1595.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1595.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1595.extra 4))⟩, Sum.inl 3)]

private theorem increasing1595 : MostafaCompact.increasing (vertices1595.toList.map (vertexKey code1595)) = true := Eq.refl true

private theorem verticesChecked1595 : (letI := codeOrder code1595; vertexVector code1595.Vertex) = vertices1595 :=
  vertexVector_of_increasing code1595 vertices1595 increasing1595

private theorem edgesChecked1595 : ((orderedEdges code1595) == edges1595) = true := Eq.refl true

private theorem adjRaw1595 : ((predecessorsFrom code1595 vertices1595 edges1595).toList == adj1595.toList) = true := Eq.refl true

private theorem adjChecked1595 : (letI := codeOrder code1595; indexedPredecessors code1595.graph) = adj1595 := by
  rw [← predecessorsFrom_eq, verticesChecked1595, beq_iff_eq.mp edgesChecked1595]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1595)

private theorem serial1595 : serialCode code1595 = [17, 289, 309, 560, 564] := Eq.refl [17, 289, 309, 560, 564]

private theorem decoded1595 : decodeKey 4 [17, 289, 309, 560, 564] = some code1595 := by
  rw [← serial1595]
  exact decodeKey_serial code1595 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1584).take 12 = [[17, 289, 306, 560, 567], [17, 289, 306, 561, 566], [17, 289, 306, 562, 565], [17, 289, 306, 563, 564], [17, 289, 307, 560, 566], [17, 289, 307, 561, 565], [17, 289, 307, 562, 564], [17, 289, 307, 563, 563], [17, 289, 308, 560, 565], [17, 289, 308, 561, 564], [17, 289, 308, 562, 563], [17, 289, 309, 560, 564]] :=
  Eq.refl [[17, 289, 306, 560, 567], [17, 289, 306, 561, 566], [17, 289, 306, 562, 565], [17, 289, 306, 563, 564], [17, 289, 307, 560, 566], [17, 289, 307, 561, 565], [17, 289, 307, 562, 564], [17, 289, 307, 563, 563], [17, 289, 308, 560, 565], [17, 289, 308, 561, 564], [17, 289, 308, 562, 563], [17, 289, 309, 560, 564]]

theorem slice1584 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1584 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1584 (MostafaFinal.strict_of_compact code1584 adj1584 witness1584
    scaled1584 2 adjChecked1584.symm bfs1584 scores1584 margin1584)
  (scoresOn_cons decoded1585 (MostafaFinal.strict_of_compact code1585 adj1585 witness1585
    scaled1585 2 adjChecked1585.symm bfs1585 scores1585 margin1585)
  (scoresOn_cons decoded1586 (MostafaFinal.strict_of_compact code1586 adj1586 witness1586
    scaled1586 2 adjChecked1586.symm bfs1586 scores1586 margin1586)
  (scoresOn_cons decoded1587 (MostafaFinal.strict_of_compact code1587 adj1587 witness1587
    scaled1587 2 adjChecked1587.symm bfs1587 scores1587 margin1587)
  (scoresOn_cons decoded1588 (MostafaFinal.strict_of_compact code1588 adj1588 witness1588
    scaled1588 2 adjChecked1588.symm bfs1588 scores1588 margin1588)
  (scoresOn_cons decoded1589 (MostafaFinal.strict_of_compact code1589 adj1589 witness1589
    scaled1589 6 adjChecked1589.symm bfs1589 scores1589 margin1589)
  (scoresOn_cons decoded1590 (MostafaFinal.strict_of_compact code1590 adj1590 witness1590
    scaled1590 2 adjChecked1590.symm bfs1590 scores1590 margin1590)
  (scoresOn_cons decoded1591 (MostafaFinal.strict_of_compact code1591 adj1591 witness1591
    scaled1591 6 adjChecked1591.symm bfs1591 scores1591 margin1591)
  (scoresOn_cons decoded1592 (MostafaFinal.strict_of_compact code1592 adj1592 witness1592
    scaled1592 2 adjChecked1592.symm bfs1592 scores1592 margin1592)
  (scoresOn_cons decoded1593 (MostafaFinal.strict_of_compact code1593 adj1593 witness1593
    scaled1593 2 adjChecked1593.symm bfs1593 scores1593 margin1593)
  (scoresOn_cons decoded1594 (MostafaFinal.strict_of_compact code1594 adj1594 witness1594
    scaled1594 2 adjChecked1594.symm bfs1594 scores1594 margin1594)
  (scoresOn_cons decoded1595 (MostafaFinal.strict_of_compact code1595 adj1595 witness1595
    scaled1595 2 adjChecked1595.symm bfs1595 scores1595 margin1595)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1584N12
