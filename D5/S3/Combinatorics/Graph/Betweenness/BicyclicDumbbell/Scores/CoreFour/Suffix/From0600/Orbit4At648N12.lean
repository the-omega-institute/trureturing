/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At648N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 648 through 659. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At648N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code648 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 1, 2, 3, 4].get⟩

private def adj648 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 10], [2, 3], [7, 11, 14], [2, 7], [5, 6], [3, 9], [8, 10], [3, 9], [5, 12], [11, 13], [12, 14], [5, 13]]

private def witness648 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (7, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (7, 1), (6, 1), (2, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (7, 1), (6, 1), (2, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled648 : Vector Nat 15 := #v[0, 26, 118, 67, 80, 82, 96, 90, 12, 1, 12, 22, 2, 2, 22]

private theorem bfs648 : bfsCheck 15 (adjData adj648) (witnessData witness648) = true := Eq.refl true

private theorem scores648 : scoresCheck 15 2 (witnessData witness648) scaled648.toList = true := Eq.refl true

private theorem margin648 : marginCheck 15 (adjData adj648) scaled648.toList = true := Eq.refl true

private def vertices648 : Vector code648.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code648.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code648.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code648.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code648.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code648.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code648.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code648.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code648.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code648.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code648.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code648.extra 4))⟩]

private def edges648 : List (code648.Vertex × code648.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code648.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code648.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code648.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code648.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code648.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code648.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code648.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code648.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code648.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code648.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code648.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code648.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code648.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code648.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code648.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code648.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code648.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code648.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code648.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code648.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code648.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code648.extra 4))⟩, Sum.inl 3)]

private theorem increasing648 : MostafaCompact.increasing (vertices648.toList.map (vertexKey code648)) = true := Eq.refl true

private theorem verticesChecked648 : (letI := codeOrder code648; vertexVector code648.Vertex) = vertices648 :=
  vertexVector_of_increasing code648 vertices648 increasing648

private theorem edgesChecked648 : ((orderedEdges code648) == edges648) = true := Eq.refl true

private theorem adjRaw648 : ((predecessorsFrom code648 vertices648 edges648).toList == adj648.toList) = true := Eq.refl true

private theorem adjChecked648 : (letI := codeOrder code648; indexedPredecessors code648.graph) = adj648 := by
  rw [← predecessorsFrom_eq, verticesChecked648, beq_iff_eq.mp edgesChecked648]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw648)

private theorem serial648 : serialCode code648 = [17, 289, 306, 547, 820] := Eq.refl [17, 289, 306, 547, 820]

private theorem decoded648 : decodeKey 4 [17, 289, 306, 547, 820] = some code648 := by
  rw [← serial648]
  exact decodeKey_serial code648 (by decide) (by decide +kernel)

private def code649 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 1, 2, 4, 3].get⟩

private def adj649 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 8, 11], [2, 3], [7, 12, 14], [2, 7], [5, 6], [3, 9], [8, 10], [9, 11], [3, 10], [5, 13], [12, 14], [5, 13]]

private def witness649 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (7, 1), (5, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (7, 1), (5, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (7, 2), (6, 2), (2, 2), (4, 2), (3, 2), (8, 2), (9, 2), (9, 2), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled649 : Vector Nat 15 := #v[0, 26, 120, 82, 90, 67, 90, 80, 22, 2, 2, 22, 12, 1, 12]

private theorem bfs649 : bfsCheck 15 (adjData adj649) (witnessData witness649) = true := Eq.refl true

private theorem scores649 : scoresCheck 15 2 (witnessData witness649) scaled649.toList = true := Eq.refl true

private theorem margin649 : marginCheck 15 (adjData adj649) scaled649.toList = true := Eq.refl true

private def vertices649 : Vector code649.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code649.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code649.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code649.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code649.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code649.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code649.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code649.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code649.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code649.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code649.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code649.extra 4))⟩]

private def edges649 : List (code649.Vertex × code649.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code649.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code649.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code649.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code649.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code649.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code649.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code649.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code649.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code649.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code649.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code649.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code649.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code649.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code649.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code649.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code649.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code649.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code649.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code649.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code649.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code649.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code649.extra 4))⟩, Sum.inl 3)]

private theorem increasing649 : MostafaCompact.increasing (vertices649.toList.map (vertexKey code649)) = true := Eq.refl true

private theorem verticesChecked649 : (letI := codeOrder code649; vertexVector code649.Vertex) = vertices649 :=
  vertexVector_of_increasing code649 vertices649 increasing649

private theorem edgesChecked649 : ((orderedEdges code649) == edges649) = true := Eq.refl true

private theorem adjRaw649 : ((predecessorsFrom code649 vertices649 edges649).toList == adj649.toList) = true := Eq.refl true

private theorem adjChecked649 : (letI := codeOrder code649; indexedPredecessors code649.graph) = adj649 := by
  rw [← predecessorsFrom_eq, verticesChecked649, beq_iff_eq.mp edgesChecked649]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw649)

private theorem serial649 : serialCode code649 = [17, 289, 306, 548, 819] := Eq.refl [17, 289, 306, 548, 819]

private theorem decoded649 : decodeKey 4 [17, 289, 306, 548, 819] = some code649 := by
  rw [← serial649]
  exact decodeKey_serial code649 (by decide) (by decide +kernel)

private def code650 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 1, 3, 3, 3].get⟩

private def adj650 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 9, 11], [2, 3], [8, 12, 14], [2, 7], [6, 8], [5, 7], [3, 10], [9, 11], [3, 10], [5, 13], [12, 14], [5, 13]]

private def witness650 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (8, 1), (9, 2), (8, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (8, 2), (5, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (9, 2), (10, 4), (9, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (8, 1), (9, 2), (8, 1)], #v[(7, 1), (6, 1), (5, 1), (7, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (8, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (9, 2), (10, 4), (9, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (7, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled650 : Vector Nat 15 := #v[0, 52, 236, 134, 160, 134, 192, 180, 160, 24, 2, 24, 24, 2, 24]

private theorem bfs650 : bfsCheck 15 (adjData adj650) (witnessData witness650) = true := Eq.refl true

private theorem scores650 : scoresCheck 15 4 (witnessData witness650) scaled650.toList = true := Eq.refl true

private theorem margin650 : marginCheck 15 (adjData adj650) scaled650.toList = true := Eq.refl true

private def vertices650 : Vector code650.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code650.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code650.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code650.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code650.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code650.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code650.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code650.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code650.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code650.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code650.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code650.extra 4))⟩]

private def edges650 : List (code650.Vertex × code650.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code650.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code650.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code650.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code650.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code650.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code650.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code650.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code650.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code650.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code650.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code650.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code650.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code650.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code650.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code650.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code650.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code650.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code650.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code650.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code650.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code650.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code650.extra 4))⟩, Sum.inl 3)]

private theorem increasing650 : MostafaCompact.increasing (vertices650.toList.map (vertexKey code650)) = true := Eq.refl true

private theorem verticesChecked650 : (letI := codeOrder code650; vertexVector code650.Vertex) = vertices650 :=
  vertexVector_of_increasing code650 vertices650 increasing650

private theorem edgesChecked650 : ((orderedEdges code650) == edges650) = true := Eq.refl true

private theorem adjRaw650 : ((predecessorsFrom code650 vertices650 edges650).toList == adj650.toList) = true := Eq.refl true

private theorem adjChecked650 : (letI := codeOrder code650; indexedPredecessors code650.graph) = adj650 := by
  rw [← predecessorsFrom_eq, verticesChecked650, beq_iff_eq.mp edgesChecked650]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw650)

private theorem serial650 : serialCode code650 = [17, 289, 307, 547, 819] := Eq.refl [17, 289, 307, 547, 819]

private theorem decoded650 : decodeKey 4 [17, 289, 307, 547, 819] = some code650 := by
  rw [← serial650]
  exact decodeKey_serial code650 (by decide) (by decide +kernel)

private def code651 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 2, 2, 3, 3].get⟩

private def adj651 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 11], [2, 6], [8, 12, 14], [3, 4], [2, 8], [5, 7], [3, 10], [9, 11], [3, 10], [5, 13], [12, 14], [5, 13]]

private def witness651 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (6, 1), (1, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (6, 1), (4, 1), (0, 1), (5, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (7, 1), (2, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (8, 1), (9, 2), (8, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 2), (4, 2), (8, 2), (3, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (9, 2), (10, 4), (9, 2)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (7, 1), (2, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (4, 1), (7, 1), (5, 1), (1, 1), (6, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (8, 2), (6, 2), (2, 2), (7, 2), (4, 2), (3, 2), (9, 2), (10, 4), (9, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (7, 1), (5, 1), (1, 1), (6, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled651 : Vector Nat 15 := #v[0, 52, 240, 134, 180, 134, 160, 180, 160, 24, 2, 24, 24, 2, 24]

private theorem bfs651 : bfsCheck 15 (adjData adj651) (witnessData witness651) = true := Eq.refl true

private theorem scores651 : scoresCheck 15 4 (witnessData witness651) scaled651.toList = true := Eq.refl true

private theorem margin651 : marginCheck 15 (adjData adj651) scaled651.toList = true := Eq.refl true

private def vertices651 : Vector code651.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code651.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code651.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code651.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code651.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code651.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code651.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code651.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code651.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code651.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code651.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code651.extra 4))⟩]

private def edges651 : List (code651.Vertex × code651.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code651.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code651.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code651.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code651.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code651.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code651.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code651.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code651.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code651.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code651.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code651.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code651.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code651.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code651.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code651.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code651.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code651.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code651.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code651.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code651.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code651.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code651.extra 4))⟩, Sum.inl 3)]

private theorem increasing651 : MostafaCompact.increasing (vertices651.toList.map (vertexKey code651)) = true := Eq.refl true

private theorem verticesChecked651 : (letI := codeOrder code651; vertexVector code651.Vertex) = vertices651 :=
  vertexVector_of_increasing code651 vertices651 increasing651

private theorem edgesChecked651 : ((orderedEdges code651) == edges651) = true := Eq.refl true

private theorem adjRaw651 : ((predecessorsFrom code651 vertices651 edges651).toList == adj651.toList) = true := Eq.refl true

private theorem adjChecked651 : (letI := codeOrder code651; indexedPredecessors code651.graph) = adj651 := by
  rw [← predecessorsFrom_eq, verticesChecked651, beq_iff_eq.mp edgesChecked651]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw651)

private theorem serial651 : serialCode code651 = [17, 290, 306, 547, 819] := Eq.refl [17, 290, 306, 547, 819]

private theorem decoded651 : decodeKey 4 [17, 290, 306, 547, 819] = some code651 := by
  rw [← serial651]
  exact decodeKey_serial code651 (by decide) (by decide +kernel)

private def code652 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 0, 3, 6].get⟩

private def adj652 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 9, 14], [4, 7], [6, 8], [4, 7], [5, 10], [9, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness652 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled652 : Vector Nat 15 := #v[0, 26, 122, 48, 67, 102, 12, 1, 12, 38, 22, 6, 6, 22, 38]

private theorem bfs652 : bfsCheck 15 (adjData adj652) (witnessData witness652) = true := Eq.refl true

private theorem scores652 : scoresCheck 15 2 (witnessData witness652) scaled652.toList = true := Eq.refl true

private theorem margin652 : marginCheck 15 (adjData adj652) scaled652.toList = true := Eq.refl true

private def vertices652 : Vector code652.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code652.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code652.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code652.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code652.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code652.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code652.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code652.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code652.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code652.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code652.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code652.extra 4))⟩]

private def edges652 : List (code652.Vertex × code652.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code652.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code652.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code652.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code652.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code652.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code652.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code652.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code652.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code652.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code652.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code652.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code652.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code652.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code652.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code652.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code652.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code652.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code652.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code652.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code652.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code652.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code652.extra 4))⟩, Sum.inl 3)]

private theorem increasing652 : MostafaCompact.increasing (vertices652.toList.map (vertexKey code652)) = true := Eq.refl true

private theorem verticesChecked652 : (letI := codeOrder code652; vertexVector code652.Vertex) = vertices652 :=
  vertexVector_of_increasing code652 vertices652 increasing652

private theorem edgesChecked652 : ((orderedEdges code652) == edges652) = true := Eq.refl true

private theorem adjRaw652 : ((predecessorsFrom code652 vertices652 edges652).toList == adj652.toList) = true := Eq.refl true

private theorem adjChecked652 : (letI := codeOrder code652; indexedPredecessors code652.graph) = adj652 := by
  rw [← predecessorsFrom_eq, verticesChecked652, beq_iff_eq.mp edgesChecked652]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw652)

private theorem serial652 : serialCode code652 = [18, 288, 304, 547, 822] := Eq.refl [18, 288, 304, 547, 822]

private theorem decoded652 : decodeKey 4 [18, 288, 304, 547, 822] = some code652 := by
  rw [← serial652]
  exact decodeKey_serial code652 (by decide) (by decide +kernel)

private def code653 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 0, 4, 5].get⟩

private def adj653 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 9], [2, 10, 14], [4, 7], [6, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness653 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (5, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled653 : Vector Nat 15 := #v[0, 26, 126, 48, 82, 94, 22, 2, 2, 22, 31, 13, 4, 13, 31]

private theorem bfs653 : bfsCheck 15 (adjData adj653) (witnessData witness653) = true := Eq.refl true

private theorem scores653 : scoresCheck 15 2 (witnessData witness653) scaled653.toList = true := Eq.refl true

private theorem margin653 : marginCheck 15 (adjData adj653) scaled653.toList = true := Eq.refl true

private def vertices653 : Vector code653.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code653.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code653.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code653.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code653.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code653.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code653.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code653.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code653.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code653.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code653.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code653.extra 4))⟩]

private def edges653 : List (code653.Vertex × code653.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code653.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code653.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code653.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code653.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code653.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code653.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code653.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code653.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code653.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code653.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code653.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code653.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code653.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code653.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code653.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code653.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code653.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code653.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code653.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code653.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code653.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code653.extra 4))⟩, Sum.inl 3)]

private theorem increasing653 : MostafaCompact.increasing (vertices653.toList.map (vertexKey code653)) = true := Eq.refl true

private theorem verticesChecked653 : (letI := codeOrder code653; vertexVector code653.Vertex) = vertices653 :=
  vertexVector_of_increasing code653 vertices653 increasing653

private theorem edgesChecked653 : ((orderedEdges code653) == edges653) = true := Eq.refl true

private theorem adjRaw653 : ((predecessorsFrom code653 vertices653 edges653).toList == adj653.toList) = true := Eq.refl true

private theorem adjChecked653 : (letI := codeOrder code653; indexedPredecessors code653.graph) = adj653 := by
  rw [← predecessorsFrom_eq, verticesChecked653, beq_iff_eq.mp edgesChecked653]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw653)

private theorem serial653 : serialCode code653 = [18, 288, 304, 548, 821] := Eq.refl [18, 288, 304, 548, 821]

private theorem decoded653 : decodeKey 4 [18, 288, 304, 548, 821] = some code653 := by
  rw [← serial653]
  exact decodeKey_serial code653 (by decide) (by decide +kernel)

private def code654 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 1, 3, 5].get⟩

private def adj654 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 10, 14], [2, 5], [4, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness654 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (6, 2), (3, 2), (4, 2), (7, 2), (8, 4), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled654 : Vector Nat 15 := #v[0, 52, 244, 96, 134, 188, 192, 24, 2, 24, 62, 26, 8, 26, 62]

private theorem bfs654 : bfsCheck 15 (adjData adj654) (witnessData witness654) = true := Eq.refl true

private theorem scores654 : scoresCheck 15 4 (witnessData witness654) scaled654.toList = true := Eq.refl true

private theorem margin654 : marginCheck 15 (adjData adj654) scaled654.toList = true := Eq.refl true

private def vertices654 : Vector code654.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code654.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code654.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code654.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code654.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code654.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code654.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code654.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code654.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code654.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code654.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code654.extra 4))⟩]

private def edges654 : List (code654.Vertex × code654.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code654.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code654.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code654.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code654.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code654.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code654.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code654.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code654.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code654.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code654.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code654.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code654.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code654.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code654.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code654.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code654.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code654.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code654.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code654.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code654.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code654.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code654.extra 4))⟩, Sum.inl 3)]

private theorem increasing654 : MostafaCompact.increasing (vertices654.toList.map (vertexKey code654)) = true := Eq.refl true

private theorem verticesChecked654 : (letI := codeOrder code654; vertexVector code654.Vertex) = vertices654 :=
  vertexVector_of_increasing code654 vertices654 increasing654

private theorem edgesChecked654 : ((orderedEdges code654) == edges654) = true := Eq.refl true

private theorem adjRaw654 : ((predecessorsFrom code654 vertices654 edges654).toList == adj654.toList) = true := Eq.refl true

private theorem adjChecked654 : (letI := codeOrder code654; indexedPredecessors code654.graph) = adj654 := by
  rw [← predecessorsFrom_eq, verticesChecked654, beq_iff_eq.mp edgesChecked654]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw654)

private theorem serial654 : serialCode code654 = [18, 288, 305, 547, 821] := Eq.refl [18, 288, 305, 547, 821]

private theorem decoded654 : decodeKey 4 [18, 288, 305, 547, 821] = some code654 := by
  rw [← serial654]
  exact decodeKey_serial code654 (by decide) (by decide +kernel)

private def code655 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 1, 4, 4].get⟩

private def adj655 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 10], [6, 11, 14], [2, 5], [4, 8], [7, 9], [8, 10], [4, 9], [5, 12], [11, 13], [12, 14], [5, 13]]

private def witness655 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled655 : Vector Nat 15 := #v[0, 13, 63, 24, 41, 41, 45, 11, 1, 1, 11, 11, 1, 1, 11]

private theorem bfs655 : bfsCheck 15 (adjData adj655) (witnessData witness655) = true := Eq.refl true

private theorem scores655 : scoresCheck 15 1 (witnessData witness655) scaled655.toList = true := Eq.refl true

private theorem margin655 : marginCheck 15 (adjData adj655) scaled655.toList = true := Eq.refl true

private def vertices655 : Vector code655.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code655.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code655.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code655.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code655.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code655.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code655.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code655.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code655.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code655.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code655.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code655.extra 4))⟩]

private def edges655 : List (code655.Vertex × code655.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code655.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code655.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code655.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code655.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code655.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code655.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code655.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code655.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code655.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code655.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code655.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code655.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code655.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code655.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code655.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code655.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code655.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code655.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code655.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code655.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code655.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code655.extra 4))⟩, Sum.inl 3)]

private theorem increasing655 : MostafaCompact.increasing (vertices655.toList.map (vertexKey code655)) = true := Eq.refl true

private theorem verticesChecked655 : (letI := codeOrder code655; vertexVector code655.Vertex) = vertices655 :=
  vertexVector_of_increasing code655 vertices655 increasing655

private theorem edgesChecked655 : ((orderedEdges code655) == edges655) = true := Eq.refl true

private theorem adjRaw655 : ((predecessorsFrom code655 vertices655 edges655).toList == adj655.toList) = true := Eq.refl true

private theorem adjChecked655 : (letI := codeOrder code655; indexedPredecessors code655.graph) = adj655 := by
  rw [← predecessorsFrom_eq, verticesChecked655, beq_iff_eq.mp edgesChecked655]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw655)

private theorem serial655 : serialCode code655 = [18, 288, 305, 548, 820] := Eq.refl [18, 288, 305, 548, 820]

private theorem decoded655 : decodeKey 4 [18, 288, 305, 548, 820] = some code655 := by
  rw [← serial655]
  exact decodeKey_serial code655 (by decide) (by decide +kernel)

private def code656 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 1, 5, 3].get⟩

private def adj656 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 11], [6, 12, 14], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [4, 10], [5, 13], [12, 14], [5, 13]]

private def witness656 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 2), (8, 4), (7, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled656 : Vector Nat 15 := #v[0, 52, 252, 96, 188, 134, 160, 62, 26, 8, 26, 62, 24, 2, 24]

private theorem bfs656 : bfsCheck 15 (adjData adj656) (witnessData witness656) = true := Eq.refl true

private theorem scores656 : scoresCheck 15 4 (witnessData witness656) scaled656.toList = true := Eq.refl true

private theorem margin656 : marginCheck 15 (adjData adj656) scaled656.toList = true := Eq.refl true

private def vertices656 : Vector code656.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code656.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code656.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code656.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code656.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code656.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code656.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code656.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code656.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code656.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code656.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code656.extra 4))⟩]

private def edges656 : List (code656.Vertex × code656.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code656.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code656.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code656.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code656.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code656.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code656.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code656.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code656.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code656.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code656.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code656.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code656.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code656.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code656.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code656.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code656.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code656.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code656.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code656.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code656.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code656.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code656.extra 4))⟩, Sum.inl 3)]

private theorem increasing656 : MostafaCompact.increasing (vertices656.toList.map (vertexKey code656)) = true := Eq.refl true

private theorem verticesChecked656 : (letI := codeOrder code656; vertexVector code656.Vertex) = vertices656 :=
  vertexVector_of_increasing code656 vertices656 increasing656

private theorem edgesChecked656 : ((orderedEdges code656) == edges656) = true := Eq.refl true

private theorem adjRaw656 : ((predecessorsFrom code656 vertices656 edges656).toList == adj656.toList) = true := Eq.refl true

private theorem adjChecked656 : (letI := codeOrder code656; indexedPredecessors code656.graph) = adj656 := by
  rw [← predecessorsFrom_eq, verticesChecked656, beq_iff_eq.mp edgesChecked656]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw656)

private theorem serial656 : serialCode code656 = [18, 288, 305, 549, 819] := Eq.refl [18, 288, 305, 549, 819]

private theorem decoded656 : decodeKey 4 [18, 288, 305, 549, 819] = some code656 := by
  rw [← serial656]
  exact decodeKey_serial code656 (by decide) (by decide +kernel)

private def code657 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 2, 3, 4].get⟩

private def adj657 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 10], [7, 11, 14], [2, 7], [5, 6], [4, 9], [8, 10], [4, 9], [5, 12], [11, 13], [12, 14], [5, 13]]

private def witness657 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 2), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled657 : Vector Nat 15 := #v[0, 26, 122, 48, 67, 82, 96, 90, 12, 1, 12, 22, 2, 2, 22]

private theorem bfs657 : bfsCheck 15 (adjData adj657) (witnessData witness657) = true := Eq.refl true

private theorem scores657 : scoresCheck 15 2 (witnessData witness657) scaled657.toList = true := Eq.refl true

private theorem margin657 : marginCheck 15 (adjData adj657) scaled657.toList = true := Eq.refl true

private def vertices657 : Vector code657.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code657.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code657.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code657.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code657.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code657.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code657.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code657.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code657.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code657.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code657.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code657.extra 4))⟩]

private def edges657 : List (code657.Vertex × code657.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code657.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code657.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code657.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code657.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code657.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code657.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code657.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code657.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code657.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code657.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code657.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code657.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code657.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code657.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code657.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code657.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code657.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code657.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code657.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code657.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code657.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code657.extra 4))⟩, Sum.inl 3)]

private theorem increasing657 : MostafaCompact.increasing (vertices657.toList.map (vertexKey code657)) = true := Eq.refl true

private theorem verticesChecked657 : (letI := codeOrder code657; vertexVector code657.Vertex) = vertices657 :=
  vertexVector_of_increasing code657 vertices657 increasing657

private theorem edgesChecked657 : ((orderedEdges code657) == edges657) = true := Eq.refl true

private theorem adjRaw657 : ((predecessorsFrom code657 vertices657 edges657).toList == adj657.toList) = true := Eq.refl true

private theorem adjChecked657 : (letI := codeOrder code657; indexedPredecessors code657.graph) = adj657 := by
  rw [← predecessorsFrom_eq, verticesChecked657, beq_iff_eq.mp edgesChecked657]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw657)

private theorem serial657 : serialCode code657 = [18, 288, 306, 547, 820] := Eq.refl [18, 288, 306, 547, 820]

private theorem decoded657 : decodeKey 4 [18, 288, 306, 547, 820] = some code657 := by
  rw [← serial657]
  exact decodeKey_serial code657 (by decide) (by decide +kernel)

private def code658 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 2, 4, 3].get⟩

private def adj658 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 11], [7, 12, 14], [2, 7], [5, 6], [4, 9], [8, 10], [9, 11], [4, 10], [5, 13], [12, 14], [5, 13]]

private def witness658 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 2), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled658 : Vector Nat 15 := #v[0, 26, 126, 48, 82, 67, 90, 80, 22, 2, 2, 22, 12, 1, 12]

private theorem bfs658 : bfsCheck 15 (adjData adj658) (witnessData witness658) = true := Eq.refl true

private theorem scores658 : scoresCheck 15 2 (witnessData witness658) scaled658.toList = true := Eq.refl true

private theorem margin658 : marginCheck 15 (adjData adj658) scaled658.toList = true := Eq.refl true

private def vertices658 : Vector code658.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code658.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code658.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code658.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code658.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code658.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code658.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code658.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code658.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code658.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code658.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code658.extra 4))⟩]

private def edges658 : List (code658.Vertex × code658.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code658.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code658.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code658.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code658.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code658.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code658.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code658.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code658.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code658.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code658.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code658.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code658.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code658.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code658.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code658.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code658.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code658.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code658.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code658.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code658.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code658.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code658.extra 4))⟩, Sum.inl 3)]

private theorem increasing658 : MostafaCompact.increasing (vertices658.toList.map (vertexKey code658)) = true := Eq.refl true

private theorem verticesChecked658 : (letI := codeOrder code658; vertexVector code658.Vertex) = vertices658 :=
  vertexVector_of_increasing code658 vertices658 increasing658

private theorem edgesChecked658 : ((orderedEdges code658) == edges658) = true := Eq.refl true

private theorem adjRaw658 : ((predecessorsFrom code658 vertices658 edges658).toList == adj658.toList) = true := Eq.refl true

private theorem adjChecked658 : (letI := codeOrder code658; indexedPredecessors code658.graph) = adj658 := by
  rw [← predecessorsFrom_eq, verticesChecked658, beq_iff_eq.mp edgesChecked658]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw658)

private theorem serial658 : serialCode code658 = [18, 288, 306, 548, 819] := Eq.refl [18, 288, 306, 548, 819]

private theorem decoded658 : decodeKey 4 [18, 288, 306, 548, 819] = some code658 := by
  rw [← serial658]
  exact decodeKey_serial code658 (by decide) (by decide +kernel)

private def code659 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 3, 3, 3].get⟩

private def adj659 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 11], [8, 12, 14], [2, 7], [6, 8], [5, 7], [4, 10], [9, 11], [4, 10], [5, 13], [12, 14], [5, 13]]

private def witness659 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (5, 1), (6, 2), (5, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 2), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 2), (7, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (7, 2), (4, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled659 : Vector Nat 15 := #v[0, 52, 244, 96, 134, 134, 192, 180, 160, 24, 2, 24, 24, 2, 24]

private theorem bfs659 : bfsCheck 15 (adjData adj659) (witnessData witness659) = true := Eq.refl true

private theorem scores659 : scoresCheck 15 4 (witnessData witness659) scaled659.toList = true := Eq.refl true

private theorem margin659 : marginCheck 15 (adjData adj659) scaled659.toList = true := Eq.refl true

private def vertices659 : Vector code659.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code659.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code659.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code659.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code659.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code659.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code659.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code659.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code659.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code659.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code659.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code659.extra 4))⟩]

private def edges659 : List (code659.Vertex × code659.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code659.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code659.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code659.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code659.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code659.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code659.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code659.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code659.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code659.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code659.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code659.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code659.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code659.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code659.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code659.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code659.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code659.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code659.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code659.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code659.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code659.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code659.extra 4))⟩, Sum.inl 3)]

private theorem increasing659 : MostafaCompact.increasing (vertices659.toList.map (vertexKey code659)) = true := Eq.refl true

private theorem verticesChecked659 : (letI := codeOrder code659; vertexVector code659.Vertex) = vertices659 :=
  vertexVector_of_increasing code659 vertices659 increasing659

private theorem edgesChecked659 : ((orderedEdges code659) == edges659) = true := Eq.refl true

private theorem adjRaw659 : ((predecessorsFrom code659 vertices659 edges659).toList == adj659.toList) = true := Eq.refl true

private theorem adjChecked659 : (letI := codeOrder code659; indexedPredecessors code659.graph) = adj659 := by
  rw [← predecessorsFrom_eq, verticesChecked659, beq_iff_eq.mp edgesChecked659]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw659)

private theorem serial659 : serialCode code659 = [18, 288, 307, 547, 819] := Eq.refl [18, 288, 307, 547, 819]

private theorem decoded659 : decodeKey 4 [18, 288, 307, 547, 819] = some code659 := by
  rw [← serial659]
  exact decodeKey_serial code659 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 648).take 12 = [[17, 289, 306, 547, 820], [17, 289, 306, 548, 819], [17, 289, 307, 547, 819], [17, 290, 306, 547, 819], [18, 288, 304, 547, 822], [18, 288, 304, 548, 821], [18, 288, 305, 547, 821], [18, 288, 305, 548, 820], [18, 288, 305, 549, 819], [18, 288, 306, 547, 820], [18, 288, 306, 548, 819], [18, 288, 307, 547, 819]] :=
  Eq.refl [[17, 289, 306, 547, 820], [17, 289, 306, 548, 819], [17, 289, 307, 547, 819], [17, 290, 306, 547, 819], [18, 288, 304, 547, 822], [18, 288, 304, 548, 821], [18, 288, 305, 547, 821], [18, 288, 305, 548, 820], [18, 288, 305, 549, 819], [18, 288, 306, 547, 820], [18, 288, 306, 548, 819], [18, 288, 307, 547, 819]]

theorem slice648 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 648 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded648 (MostafaFinal.strict_of_compact code648 adj648 witness648
    scaled648 2 adjChecked648.symm bfs648 scores648 margin648)
  (scoresOn_cons decoded649 (MostafaFinal.strict_of_compact code649 adj649 witness649
    scaled649 2 adjChecked649.symm bfs649 scores649 margin649)
  (scoresOn_cons decoded650 (MostafaFinal.strict_of_compact code650 adj650 witness650
    scaled650 4 adjChecked650.symm bfs650 scores650 margin650)
  (scoresOn_cons decoded651 (MostafaFinal.strict_of_compact code651 adj651 witness651
    scaled651 4 adjChecked651.symm bfs651 scores651 margin651)
  (scoresOn_cons decoded652 (MostafaFinal.strict_of_compact code652 adj652 witness652
    scaled652 2 adjChecked652.symm bfs652 scores652 margin652)
  (scoresOn_cons decoded653 (MostafaFinal.strict_of_compact code653 adj653 witness653
    scaled653 2 adjChecked653.symm bfs653 scores653 margin653)
  (scoresOn_cons decoded654 (MostafaFinal.strict_of_compact code654 adj654 witness654
    scaled654 4 adjChecked654.symm bfs654 scores654 margin654)
  (scoresOn_cons decoded655 (MostafaFinal.strict_of_compact code655 adj655 witness655
    scaled655 1 adjChecked655.symm bfs655 scores655 margin655)
  (scoresOn_cons decoded656 (MostafaFinal.strict_of_compact code656 adj656 witness656
    scaled656 4 adjChecked656.symm bfs656 scores656 margin656)
  (scoresOn_cons decoded657 (MostafaFinal.strict_of_compact code657 adj657 witness657
    scaled657 2 adjChecked657.symm bfs657 scores657 margin657)
  (scoresOn_cons decoded658 (MostafaFinal.strict_of_compact code658 adj658 witness658
    scaled658 2 adjChecked658.symm bfs658 scores658 margin658)
  (scoresOn_cons decoded659 (MostafaFinal.strict_of_compact code659 adj659 witness659
    scaled659 4 adjChecked659.symm bfs659 scores659 margin659)
  (scoresOn_nil 4)))))))))))))

end Orbit4At648N12
