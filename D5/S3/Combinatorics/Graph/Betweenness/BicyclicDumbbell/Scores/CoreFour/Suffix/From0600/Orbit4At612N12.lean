/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At612N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 612 through 623. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At612N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code612 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 7, 3].get⟩

private def adj612 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 14], [4, 10, 12], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 13], [3, 11], [10, 12], [3, 11], [9, 14], [2, 13]]

private def witness612 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 2), (4, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 2), (1, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (2, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (7, 2), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (8, 2), (9, 4), (8, 2), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 2), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (8, 2), (9, 4), (8, 2), (1, 1), (0, 1), (1, 1), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (2, 2), (1, 1), (0, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1)]]

private def scaled612 : Vector Nat 15 := #v[0, 212, 214, 134, 160, 88, 60, 32, 18, 32, 24, 2, 24, 60, 88]

private theorem bfs612 : bfsCheck 15 (adjData adj612) (witnessData witness612) = true := Eq.refl true

private theorem scores612 : scoresCheck 15 4 (witnessData witness612) scaled612.toList = true := Eq.refl true

private theorem margin612 : marginCheck 15 (adjData adj612) scaled612.toList = true := Eq.refl true

private def vertices612 : Vector code612.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code612.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code612.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code612.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code612.extra 4))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code612.extra 3))⟩]

private def edges612 : List (code612.Vertex × code612.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code612.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code612.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code612.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code612.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code612.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code612.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code612.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code612.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code612.extra 3))⟩), (Sum.inr ⟨3, (⟨6, by decide⟩ : Fin (code612.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code612.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code612.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code612.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code612.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code612.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code612.extra 4))⟩, Sum.inl 3)]

private theorem increasing612 : MostafaCompact.increasing (vertices612.toList.map (vertexKey code612)) = true := Eq.refl true

private theorem verticesChecked612 : (letI := codeOrder code612; vertexVector code612.Vertex) = vertices612 :=
  vertexVector_of_increasing code612 vertices612 increasing612

private theorem edgesChecked612 : ((orderedEdges code612) == edges612) = true := Eq.refl true

private theorem adjRaw612 : ((predecessorsFrom code612 vertices612 edges612).toList == adj612.toList) = true := Eq.refl true

private theorem adjChecked612 : (letI := codeOrder code612; indexedPredecessors code612.graph) = adj612 := by
  rw [← predecessorsFrom_eq, verticesChecked612, beq_iff_eq.mp edgesChecked612]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw612)

private theorem serial612 : serialCode code612 = [16, 288, 305, 551, 819] := Eq.refl [16, 288, 305, 551, 819]

private theorem decoded612 : decodeKey 4 [16, 288, 305, 551, 819] = some code612 := by
  rw [← serial612]
  exact decodeKey_serial code612 (by decide) (by decide +kernel)

private def code613 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 3, 6].get⟩

private def adj613 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 9, 14], [1, 5], [3, 4], [2, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness613 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (7, 1), (3, 1), (5, 1), (4, 1), (8, 1), (9, 2), (8, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (7, 1), (3, 1), (5, 1), (4, 1), (8, 1), (9, 2), (8, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled613 : Vector Nat 15 := #v[0, 98, 67, 102, 96, 98, 12, 1, 12, 38, 22, 6, 6, 22, 38]

private theorem bfs613 : bfsCheck 15 (adjData adj613) (witnessData witness613) = true := Eq.refl true

private theorem scores613 : scoresCheck 15 2 (witnessData witness613) scaled613.toList = true := Eq.refl true

private theorem margin613 : marginCheck 15 (adjData adj613) scaled613.toList = true := Eq.refl true

private def vertices613 : Vector code613.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code613.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code613.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code613.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code613.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code613.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code613.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code613.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code613.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code613.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code613.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code613.extra 4))⟩]

private def edges613 : List (code613.Vertex × code613.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code613.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code613.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code613.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code613.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code613.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code613.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code613.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code613.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code613.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code613.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code613.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code613.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code613.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code613.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code613.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code613.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code613.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code613.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code613.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code613.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code613.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code613.extra 4))⟩, Sum.inl 3)]

private theorem increasing613 : MostafaCompact.increasing (vertices613.toList.map (vertexKey code613)) = true := Eq.refl true

private theorem verticesChecked613 : (letI := codeOrder code613; vertexVector code613.Vertex) = vertices613 :=
  vertexVector_of_increasing code613 vertices613 increasing613

private theorem edgesChecked613 : ((orderedEdges code613) == edges613) = true := Eq.refl true

private theorem adjRaw613 : ((predecessorsFrom code613 vertices613 edges613).toList == adj613.toList) = true := Eq.refl true

private theorem adjChecked613 : (letI := codeOrder code613; indexedPredecessors code613.graph) = adj613 := by
  rw [← predecessorsFrom_eq, verticesChecked613, beq_iff_eq.mp edgesChecked613]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw613)

private theorem serial613 : serialCode code613 = [16, 288, 306, 547, 822] := Eq.refl [16, 288, 306, 547, 822]

private theorem decoded613 : decodeKey 4 [16, 288, 306, 547, 822] = some code613 := by
  rw [← serial613]
  exact decodeKey_serial code613 (by decide) (by decide +kernel)

private def code614 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 4, 5].get⟩

private def adj614 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 9], [5, 10, 14], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [2, 8], [3, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness614 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (7, 2), (3, 2), (5, 2), (4, 2), (8, 2), (9, 2), (9, 2), (8, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled614 : Vector Nat 15 := #v[0, 106, 82, 94, 98, 96, 22, 2, 2, 22, 31, 13, 4, 13, 31]

private theorem bfs614 : bfsCheck 15 (adjData adj614) (witnessData witness614) = true := Eq.refl true

private theorem scores614 : scoresCheck 15 2 (witnessData witness614) scaled614.toList = true := Eq.refl true

private theorem margin614 : marginCheck 15 (adjData adj614) scaled614.toList = true := Eq.refl true

private def vertices614 : Vector code614.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code614.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code614.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code614.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code614.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code614.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code614.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code614.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code614.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code614.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code614.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code614.extra 4))⟩]

private def edges614 : List (code614.Vertex × code614.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code614.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code614.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code614.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code614.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code614.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code614.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code614.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code614.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code614.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code614.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code614.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code614.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code614.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code614.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code614.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code614.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code614.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code614.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code614.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code614.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code614.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code614.extra 4))⟩, Sum.inl 3)]

private theorem increasing614 : MostafaCompact.increasing (vertices614.toList.map (vertexKey code614)) = true := Eq.refl true

private theorem verticesChecked614 : (letI := codeOrder code614; vertexVector code614.Vertex) = vertices614 :=
  vertexVector_of_increasing code614 vertices614 increasing614

private theorem edgesChecked614 : ((orderedEdges code614) == edges614) = true := Eq.refl true

private theorem adjRaw614 : ((predecessorsFrom code614 vertices614 edges614).toList == adj614.toList) = true := Eq.refl true

private theorem adjChecked614 : (letI := codeOrder code614; indexedPredecessors code614.graph) = adj614 := by
  rw [← predecessorsFrom_eq, verticesChecked614, beq_iff_eq.mp edgesChecked614]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw614)

private theorem serial614 : serialCode code614 = [16, 288, 306, 548, 821] := Eq.refl [16, 288, 306, 548, 821]

private theorem decoded614 : decodeKey 4 [16, 288, 306, 548, 821] = some code614 := by
  rw [← serial614]
  exact decodeKey_serial code614 (by decide) (by decide +kernel)

private def code615 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 5, 4].get⟩

private def adj615 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 10], [5, 11, 14], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [2, 9], [3, 12], [11, 13], [12, 14], [3, 13]]

private def witness615 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 2), (4, 2), (3, 2), (7, 2), (5, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled615 : Vector Nat 15 := #v[0, 110, 94, 82, 96, 90, 31, 13, 4, 13, 31, 22, 2, 2, 22]

private theorem bfs615 : bfsCheck 15 (adjData adj615) (witnessData witness615) = true := Eq.refl true

private theorem scores615 : scoresCheck 15 2 (witnessData witness615) scaled615.toList = true := Eq.refl true

private theorem margin615 : marginCheck 15 (adjData adj615) scaled615.toList = true := Eq.refl true

private def vertices615 : Vector code615.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code615.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code615.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code615.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code615.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code615.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code615.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code615.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code615.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code615.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code615.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code615.extra 4))⟩]

private def edges615 : List (code615.Vertex × code615.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code615.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code615.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code615.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code615.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code615.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code615.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code615.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code615.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code615.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code615.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code615.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code615.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code615.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code615.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code615.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code615.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code615.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code615.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code615.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code615.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code615.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code615.extra 4))⟩, Sum.inl 3)]

private theorem increasing615 : MostafaCompact.increasing (vertices615.toList.map (vertexKey code615)) = true := Eq.refl true

private theorem verticesChecked615 : (letI := codeOrder code615; vertexVector code615.Vertex) = vertices615 :=
  vertexVector_of_increasing code615 vertices615 increasing615

private theorem edgesChecked615 : ((orderedEdges code615) == edges615) = true := Eq.refl true

private theorem adjRaw615 : ((predecessorsFrom code615 vertices615 edges615).toList == adj615.toList) = true := Eq.refl true

private theorem adjChecked615 : (letI := codeOrder code615; indexedPredecessors code615.graph) = adj615 := by
  rw [← predecessorsFrom_eq, verticesChecked615, beq_iff_eq.mp edgesChecked615]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw615)

private theorem serial615 : serialCode code615 = [16, 288, 306, 549, 820] := Eq.refl [16, 288, 306, 549, 820]

private theorem decoded615 : decodeKey 4 [16, 288, 306, 549, 820] = some code615 := by
  rw [← serial615]
  exact decodeKey_serial code615 (by decide) (by decide +kernel)

private def code616 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 2, 6, 3].get⟩

private def adj616 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 6, 14], [5, 11, 13], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 14], [3, 12], [11, 13], [3, 12], [2, 10]]

private def witness616 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (2, 2), (1, 1), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (7, 1), (5, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 1), (9, 2), (8, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (7, 1), (5, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (8, 1), (9, 2), (8, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1), (1, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (0, 1), (1, 1), (2, 2), (6, 1)], #v[(6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (1, 1), (0, 1), (1, 1), (7, 2)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 2), (1, 1), (0, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (0, 1)]]

private def scaled616 : Vector Nat 15 := #v[0, 110, 102, 67, 90, 80, 38, 22, 6, 6, 22, 12, 1, 12, 38]

private theorem bfs616 : bfsCheck 15 (adjData adj616) (witnessData witness616) = true := Eq.refl true

private theorem scores616 : scoresCheck 15 2 (witnessData witness616) scaled616.toList = true := Eq.refl true

private theorem margin616 : marginCheck 15 (adjData adj616) scaled616.toList = true := Eq.refl true

private def vertices616 : Vector code616.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code616.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code616.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code616.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code616.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code616.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code616.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code616.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code616.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code616.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code616.extra 4))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code616.extra 3))⟩]

private def edges616 : List (code616.Vertex × code616.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code616.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code616.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code616.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code616.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code616.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code616.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code616.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code616.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code616.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code616.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code616.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code616.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code616.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code616.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code616.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code616.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code616.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code616.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code616.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code616.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code616.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code616.extra 4))⟩, Sum.inl 3)]

private theorem increasing616 : MostafaCompact.increasing (vertices616.toList.map (vertexKey code616)) = true := Eq.refl true

private theorem verticesChecked616 : (letI := codeOrder code616; vertexVector code616.Vertex) = vertices616 :=
  vertexVector_of_increasing code616 vertices616 increasing616

private theorem edgesChecked616 : ((orderedEdges code616) == edges616) = true := Eq.refl true

private theorem adjRaw616 : ((predecessorsFrom code616 vertices616 edges616).toList == adj616.toList) = true := Eq.refl true

private theorem adjChecked616 : (letI := codeOrder code616; indexedPredecessors code616.graph) = adj616 := by
  rw [← predecessorsFrom_eq, verticesChecked616, beq_iff_eq.mp edgesChecked616]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw616)

private theorem serial616 : serialCode code616 = [16, 288, 306, 550, 819] := Eq.refl [16, 288, 306, 550, 819]

private theorem decoded616 : decodeKey 4 [16, 288, 306, 550, 819] = some code616 := by
  rw [← serial616]
  exact decodeKey_serial code616 (by decide) (by decide +kernel)

private def code617 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 3, 3, 5].get⟩

private def adj617 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 10, 14], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [2, 8], [3, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness617 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(4, 2), (3, 2), (2, 2), (7, 2), (4, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (7, 1), (2, 1), (5, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (8, 2), (3, 2), (6, 2), (5, 2), (4, 2), (9, 2), (10, 4), (9, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (7, 1), (2, 1), (5, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled617 : Vector Nat 15 := #v[0, 196, 134, 188, 192, 196, 192, 24, 2, 24, 62, 26, 8, 26, 62]

private theorem bfs617 : bfsCheck 15 (adjData adj617) (witnessData witness617) = true := Eq.refl true

private theorem scores617 : scoresCheck 15 4 (witnessData witness617) scaled617.toList = true := Eq.refl true

private theorem margin617 : marginCheck 15 (adjData adj617) scaled617.toList = true := Eq.refl true

private def vertices617 : Vector code617.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code617.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code617.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code617.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code617.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code617.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code617.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code617.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code617.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code617.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code617.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code617.extra 4))⟩]

private def edges617 : List (code617.Vertex × code617.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code617.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code617.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code617.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code617.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code617.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code617.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code617.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code617.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code617.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code617.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code617.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code617.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code617.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code617.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code617.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code617.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code617.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code617.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code617.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code617.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code617.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code617.extra 4))⟩, Sum.inl 3)]

private theorem increasing617 : MostafaCompact.increasing (vertices617.toList.map (vertexKey code617)) = true := Eq.refl true

private theorem verticesChecked617 : (letI := codeOrder code617; vertexVector code617.Vertex) = vertices617 :=
  vertexVector_of_increasing code617 vertices617 increasing617

private theorem edgesChecked617 : ((orderedEdges code617) == edges617) = true := Eq.refl true

private theorem adjRaw617 : ((predecessorsFrom code617 vertices617 edges617).toList == adj617.toList) = true := Eq.refl true

private theorem adjChecked617 : (letI := codeOrder code617; indexedPredecessors code617.graph) = adj617 := by
  rw [← predecessorsFrom_eq, verticesChecked617, beq_iff_eq.mp edgesChecked617]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw617)

private theorem serial617 : serialCode code617 = [16, 288, 307, 547, 821] := Eq.refl [16, 288, 307, 547, 821]

private theorem decoded617 : decodeKey 4 [16, 288, 307, 547, 821] = some code617 := by
  rw [← serial617]
  exact decodeKey_serial code617 (by decide) (by decide +kernel)

private def code618 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 3, 4, 4].get⟩

private def adj618 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 7, 10], [6, 11, 14], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [2, 9], [3, 12], [11, 13], [12, 14], [3, 13]]

private def witness618 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(4, 1), (3, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (7, 1), (2, 1), (5, 1), (4, 1), (3, 1), (8, 1), (9, 1), (9, 1), (8, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (7, 1), (2, 1), (5, 1), (4, 1), (3, 1), (8, 1), (9, 1), (9, 1), (8, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled618 : Vector Nat 15 := #v[0, 53, 41, 41, 49, 48, 45, 11, 1, 1, 11, 11, 1, 1, 11]

private theorem bfs618 : bfsCheck 15 (adjData adj618) (witnessData witness618) = true := Eq.refl true

private theorem scores618 : scoresCheck 15 1 (witnessData witness618) scaled618.toList = true := Eq.refl true

private theorem margin618 : marginCheck 15 (adjData adj618) scaled618.toList = true := Eq.refl true

private def vertices618 : Vector code618.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code618.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code618.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code618.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code618.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code618.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code618.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code618.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code618.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code618.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code618.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code618.extra 4))⟩]

private def edges618 : List (code618.Vertex × code618.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code618.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code618.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code618.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code618.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code618.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code618.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code618.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code618.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code618.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code618.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code618.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code618.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code618.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code618.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code618.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code618.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code618.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code618.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code618.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code618.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code618.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code618.extra 4))⟩, Sum.inl 3)]

private theorem increasing618 : MostafaCompact.increasing (vertices618.toList.map (vertexKey code618)) = true := Eq.refl true

private theorem verticesChecked618 : (letI := codeOrder code618; vertexVector code618.Vertex) = vertices618 :=
  vertexVector_of_increasing code618 vertices618 increasing618

private theorem edgesChecked618 : ((orderedEdges code618) == edges618) = true := Eq.refl true

private theorem adjRaw618 : ((predecessorsFrom code618 vertices618 edges618).toList == adj618.toList) = true := Eq.refl true

private theorem adjChecked618 : (letI := codeOrder code618; indexedPredecessors code618.graph) = adj618 := by
  rw [← predecessorsFrom_eq, verticesChecked618, beq_iff_eq.mp edgesChecked618]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw618)

private theorem serial618 : serialCode code618 = [16, 288, 307, 548, 820] := Eq.refl [16, 288, 307, 548, 820]

private theorem decoded618 : decodeKey 4 [16, 288, 307, 548, 820] = some code618 := by
  rw [← serial618]
  exact decodeKey_serial code618 (by decide) (by decide +kernel)

private def code619 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 3, 5, 3].get⟩

private def adj619 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 7, 11], [6, 12, 14], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [2, 10], [3, 13], [12, 14], [3, 13]]

private def witness619 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (8, 1), (9, 2), (8, 1)], #v[(5, 2), (4, 2), (3, 2), (8, 2), (5, 2), (6, 2), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (9, 2), (10, 4), (9, 2)], #v[(4, 1), (3, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled619 : Vector Nat 15 := #v[0, 220, 188, 134, 192, 180, 160, 62, 26, 8, 26, 62, 24, 2, 24]

private theorem bfs619 : bfsCheck 15 (adjData adj619) (witnessData witness619) = true := Eq.refl true

private theorem scores619 : scoresCheck 15 4 (witnessData witness619) scaled619.toList = true := Eq.refl true

private theorem margin619 : marginCheck 15 (adjData adj619) scaled619.toList = true := Eq.refl true

private def vertices619 : Vector code619.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code619.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code619.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code619.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code619.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code619.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code619.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code619.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code619.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code619.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code619.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code619.extra 4))⟩]

private def edges619 : List (code619.Vertex × code619.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code619.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code619.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code619.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code619.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code619.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code619.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code619.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code619.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code619.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code619.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code619.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code619.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code619.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code619.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code619.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code619.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code619.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code619.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code619.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code619.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code619.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code619.extra 4))⟩, Sum.inl 3)]

private theorem increasing619 : MostafaCompact.increasing (vertices619.toList.map (vertexKey code619)) = true := Eq.refl true

private theorem verticesChecked619 : (letI := codeOrder code619; vertexVector code619.Vertex) = vertices619 :=
  vertexVector_of_increasing code619 vertices619 increasing619

private theorem edgesChecked619 : ((orderedEdges code619) == edges619) = true := Eq.refl true

private theorem adjRaw619 : ((predecessorsFrom code619 vertices619 edges619).toList == adj619.toList) = true := Eq.refl true

private theorem adjChecked619 : (letI := codeOrder code619; indexedPredecessors code619.graph) = adj619 := by
  rw [← predecessorsFrom_eq, verticesChecked619, beq_iff_eq.mp edgesChecked619]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw619)

private theorem serial619 : serialCode code619 = [16, 288, 307, 549, 819] := Eq.refl [16, 288, 307, 549, 819]

private theorem decoded619 : decodeKey 4 [16, 288, 307, 549, 819] = some code619 := by
  rw [← serial619]
  exact decodeKey_serial code619 (by decide) (by decide +kernel)

private def code620 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 4, 3, 4].get⟩

private def adj620 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 10], [7, 11, 14], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [2, 9], [3, 12], [11, 13], [12, 14], [3, 13]]

private def witness620 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 2), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(4, 2), (3, 2), (2, 2), (8, 2), (4, 2), (5, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(3, 1), (2, 1), (1, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(7, 1), (6, 1), (7, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (8, 1), (2, 1), (6, 1), (5, 1), (4, 1), (3, 1), (9, 1), (10, 2), (9, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (8, 1), (2, 1), (6, 1), (5, 1), (4, 1), (3, 1), (9, 1), (10, 2), (9, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (7, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled620 : Vector Nat 15 := #v[0, 98, 67, 82, 96, 98, 96, 90, 12, 1, 12, 22, 2, 2, 22]

private theorem bfs620 : bfsCheck 15 (adjData adj620) (witnessData witness620) = true := Eq.refl true

private theorem scores620 : scoresCheck 15 2 (witnessData witness620) scaled620.toList = true := Eq.refl true

private theorem margin620 : marginCheck 15 (adjData adj620) scaled620.toList = true := Eq.refl true

private def vertices620 : Vector code620.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code620.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code620.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code620.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code620.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code620.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code620.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code620.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code620.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code620.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code620.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code620.extra 4))⟩]

private def edges620 : List (code620.Vertex × code620.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code620.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code620.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code620.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code620.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code620.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code620.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code620.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code620.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code620.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code620.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code620.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code620.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code620.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code620.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code620.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code620.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code620.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code620.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code620.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code620.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code620.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code620.extra 4))⟩, Sum.inl 3)]

private theorem increasing620 : MostafaCompact.increasing (vertices620.toList.map (vertexKey code620)) = true := Eq.refl true

private theorem verticesChecked620 : (letI := codeOrder code620; vertexVector code620.Vertex) = vertices620 :=
  vertexVector_of_increasing code620 vertices620 increasing620

private theorem edgesChecked620 : ((orderedEdges code620) == edges620) = true := Eq.refl true

private theorem adjRaw620 : ((predecessorsFrom code620 vertices620 edges620).toList == adj620.toList) = true := Eq.refl true

private theorem adjChecked620 : (letI := codeOrder code620; indexedPredecessors code620.graph) = adj620 := by
  rw [← predecessorsFrom_eq, verticesChecked620, beq_iff_eq.mp edgesChecked620]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw620)

private theorem serial620 : serialCode code620 = [16, 288, 308, 547, 820] := Eq.refl [16, 288, 308, 547, 820]

private theorem decoded620 : decodeKey 4 [16, 288, 308, 547, 820] = some code620 := by
  rw [← serial620]
  exact decodeKey_serial code620 (by decide) (by decide +kernel)

private def code621 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 4, 4, 3].get⟩

private def adj621 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 11], [7, 12, 14], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [2, 10], [3, 13], [12, 14], [3, 13]]

private def witness621 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (6, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (2, 1), (8, 1), (4, 1), (5, 1), (6, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (9, 1), (10, 2), (9, 1)], #v[(4, 1), (3, 1), (2, 1), (8, 1), (4, 1), (5, 1), (6, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1), (9, 1), (10, 2), (9, 1)], #v[(3, 1), (2, 1), (1, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1), (8, 1), (9, 2), (8, 1)], #v[(7, 1), (6, 1), (7, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 1), (9, 1), (8, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (8, 2), (2, 2), (6, 2), (5, 2), (4, 2), (3, 2), (9, 2), (10, 2), (10, 2), (9, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (7, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 1), (9, 1), (8, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled621 : Vector Nat 15 := #v[0, 106, 82, 67, 98, 96, 90, 80, 22, 2, 2, 22, 12, 1, 12]

private theorem bfs621 : bfsCheck 15 (adjData adj621) (witnessData witness621) = true := Eq.refl true

private theorem scores621 : scoresCheck 15 2 (witnessData witness621) scaled621.toList = true := Eq.refl true

private theorem margin621 : marginCheck 15 (adjData adj621) scaled621.toList = true := Eq.refl true

private def vertices621 : Vector code621.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code621.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code621.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code621.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code621.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code621.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code621.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code621.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code621.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code621.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code621.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code621.extra 4))⟩]

private def edges621 : List (code621.Vertex × code621.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code621.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code621.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code621.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code621.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code621.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code621.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code621.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code621.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code621.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code621.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code621.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code621.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code621.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code621.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code621.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code621.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code621.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code621.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code621.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code621.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code621.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code621.extra 4))⟩, Sum.inl 3)]

private theorem increasing621 : MostafaCompact.increasing (vertices621.toList.map (vertexKey code621)) = true := Eq.refl true

private theorem verticesChecked621 : (letI := codeOrder code621; vertexVector code621.Vertex) = vertices621 :=
  vertexVector_of_increasing code621 vertices621 increasing621

private theorem edgesChecked621 : ((orderedEdges code621) == edges621) = true := Eq.refl true

private theorem adjRaw621 : ((predecessorsFrom code621 vertices621 edges621).toList == adj621.toList) = true := Eq.refl true

private theorem adjChecked621 : (letI := codeOrder code621; indexedPredecessors code621.graph) = adj621 := by
  rw [← predecessorsFrom_eq, verticesChecked621, beq_iff_eq.mp edgesChecked621]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw621)

private theorem serial621 : serialCode code621 = [16, 288, 308, 548, 819] := Eq.refl [16, 288, 308, 548, 819]

private theorem decoded621 : decodeKey 4 [16, 288, 308, 548, 819] = some code621 := by
  rw [← serial621]
  exact decodeKey_serial code621 (by decide) (by decide +kernel)

private def code622 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 5, 3, 3].get⟩

private def adj622 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 10], [11, 12, 14], [1, 5], [4, 6], [5, 7], [6, 11], [2, 9], [8, 10], [2, 9], [3, 7], [3, 13], [12, 14], [3, 13]]

private def witness622 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 2), (3, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(7, 1), (6, 1), (7, 1), (0, 1), (5, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (8, 1), (3, 1), (4, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(4, 2), (3, 2), (2, 2), (9, 2), (4, 2), (5, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(3, 1), (2, 1), (1, 1), (8, 1), (3, 1), (4, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (8, 1), (1, 1), (6, 1), (5, 1), (4, 1), (3, 1), (9, 1), (10, 2), (9, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (9, 2), (2, 2), (7, 2), (6, 2), (5, 2), (4, 2), (10, 2), (11, 4), (10, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (8, 1), (1, 1), (6, 1), (5, 1), (4, 1), (3, 1), (9, 1), (10, 2), (9, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled622 : Vector Nat 15 := #v[0, 196, 134, 134, 192, 196, 192, 180, 24, 2, 24, 160, 24, 2, 24]

private theorem bfs622 : bfsCheck 15 (adjData adj622) (witnessData witness622) = true := Eq.refl true

private theorem scores622 : scoresCheck 15 4 (witnessData witness622) scaled622.toList = true := Eq.refl true

private theorem margin622 : marginCheck 15 (adjData adj622) scaled622.toList = true := Eq.refl true

private def vertices622 : Vector code622.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code622.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code622.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code622.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code622.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code622.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code622.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code622.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code622.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code622.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code622.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code622.extra 4))⟩]

private def edges622 : List (code622.Vertex × code622.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code622.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code622.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code622.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code622.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code622.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code622.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code622.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code622.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code622.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code622.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code622.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code622.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code622.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code622.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code622.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code622.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code622.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code622.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code622.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code622.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code622.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code622.extra 4))⟩, Sum.inl 3)]

private theorem increasing622 : MostafaCompact.increasing (vertices622.toList.map (vertexKey code622)) = true := Eq.refl true

private theorem verticesChecked622 : (letI := codeOrder code622; vertexVector code622.Vertex) = vertices622 :=
  vertexVector_of_increasing code622 vertices622 increasing622

private theorem edgesChecked622 : ((orderedEdges code622) == edges622) = true := Eq.refl true

private theorem adjRaw622 : ((predecessorsFrom code622 vertices622 edges622).toList == adj622.toList) = true := Eq.refl true

private theorem adjChecked622 : (letI := codeOrder code622; indexedPredecessors code622.graph) = adj622 := by
  rw [← predecessorsFrom_eq, verticesChecked622, beq_iff_eq.mp edgesChecked622]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw622)

private theorem serial622 : serialCode code622 = [16, 288, 309, 547, 819] := Eq.refl [16, 288, 309, 547, 819]

private theorem decoded622 : decodeKey 4 [16, 288, 309, 547, 819] = some code622 := by
  rw [← serial622]
  exact decodeKey_serial code622 (by decide) (by decide +kernel)

private def code623 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 1, 3, 6].get⟩

private def adj623 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 9, 14], [1, 4], [2, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness623 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (3, 1), (4, 1), (8, 1), (9, 2), (8, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (3, 1), (4, 1), (8, 1), (9, 2), (8, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled623 : Vector Nat 15 := #v[0, 106, 67, 80, 102, 98, 12, 1, 12, 38, 22, 6, 6, 22, 38]

private theorem bfs623 : bfsCheck 15 (adjData adj623) (witnessData witness623) = true := Eq.refl true

private theorem scores623 : scoresCheck 15 2 (witnessData witness623) scaled623.toList = true := Eq.refl true

private theorem margin623 : marginCheck 15 (adjData adj623) scaled623.toList = true := Eq.refl true

private def vertices623 : Vector code623.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code623.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code623.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code623.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code623.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code623.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code623.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code623.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code623.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code623.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code623.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code623.extra 4))⟩]

private def edges623 : List (code623.Vertex × code623.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code623.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code623.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code623.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code623.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code623.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code623.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code623.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code623.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code623.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code623.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code623.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code623.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code623.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code623.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code623.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code623.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code623.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code623.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code623.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code623.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code623.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code623.extra 4))⟩, Sum.inl 3)]

private theorem increasing623 : MostafaCompact.increasing (vertices623.toList.map (vertexKey code623)) = true := Eq.refl true

private theorem verticesChecked623 : (letI := codeOrder code623; vertexVector code623.Vertex) = vertices623 :=
  vertexVector_of_increasing code623 vertices623 increasing623

private theorem edgesChecked623 : ((orderedEdges code623) == edges623) = true := Eq.refl true

private theorem adjRaw623 : ((predecessorsFrom code623 vertices623 edges623).toList == adj623.toList) = true := Eq.refl true

private theorem adjChecked623 : (letI := codeOrder code623; indexedPredecessors code623.graph) = adj623 := by
  rw [← predecessorsFrom_eq, verticesChecked623, beq_iff_eq.mp edgesChecked623]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw623)

private theorem serial623 : serialCode code623 = [16, 289, 305, 547, 822] := Eq.refl [16, 289, 305, 547, 822]

private theorem decoded623 : decodeKey 4 [16, 289, 305, 547, 822] = some code623 := by
  rw [← serial623]
  exact decodeKey_serial code623 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 612).take 12 = [[16, 288, 305, 551, 819], [16, 288, 306, 547, 822], [16, 288, 306, 548, 821], [16, 288, 306, 549, 820], [16, 288, 306, 550, 819], [16, 288, 307, 547, 821], [16, 288, 307, 548, 820], [16, 288, 307, 549, 819], [16, 288, 308, 547, 820], [16, 288, 308, 548, 819], [16, 288, 309, 547, 819], [16, 289, 305, 547, 822]] :=
  Eq.refl [[16, 288, 305, 551, 819], [16, 288, 306, 547, 822], [16, 288, 306, 548, 821], [16, 288, 306, 549, 820], [16, 288, 306, 550, 819], [16, 288, 307, 547, 821], [16, 288, 307, 548, 820], [16, 288, 307, 549, 819], [16, 288, 308, 547, 820], [16, 288, 308, 548, 819], [16, 288, 309, 547, 819], [16, 289, 305, 547, 822]]

theorem slice612 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 612 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded612 (MostafaFinal.strict_of_compact code612 adj612 witness612
    scaled612 4 adjChecked612.symm bfs612 scores612 margin612)
  (scoresOn_cons decoded613 (MostafaFinal.strict_of_compact code613 adj613 witness613
    scaled613 2 adjChecked613.symm bfs613 scores613 margin613)
  (scoresOn_cons decoded614 (MostafaFinal.strict_of_compact code614 adj614 witness614
    scaled614 2 adjChecked614.symm bfs614 scores614 margin614)
  (scoresOn_cons decoded615 (MostafaFinal.strict_of_compact code615 adj615 witness615
    scaled615 2 adjChecked615.symm bfs615 scores615 margin615)
  (scoresOn_cons decoded616 (MostafaFinal.strict_of_compact code616 adj616 witness616
    scaled616 2 adjChecked616.symm bfs616 scores616 margin616)
  (scoresOn_cons decoded617 (MostafaFinal.strict_of_compact code617 adj617 witness617
    scaled617 4 adjChecked617.symm bfs617 scores617 margin617)
  (scoresOn_cons decoded618 (MostafaFinal.strict_of_compact code618 adj618 witness618
    scaled618 1 adjChecked618.symm bfs618 scores618 margin618)
  (scoresOn_cons decoded619 (MostafaFinal.strict_of_compact code619 adj619 witness619
    scaled619 4 adjChecked619.symm bfs619 scores619 margin619)
  (scoresOn_cons decoded620 (MostafaFinal.strict_of_compact code620 adj620 witness620
    scaled620 2 adjChecked620.symm bfs620 scores620 margin620)
  (scoresOn_cons decoded621 (MostafaFinal.strict_of_compact code621 adj621 witness621
    scaled621 2 adjChecked621.symm bfs621 scores621 margin621)
  (scoresOn_cons decoded622 (MostafaFinal.strict_of_compact code622 adj622 witness622
    scaled622 4 adjChecked622.symm bfs622 scores622 margin622)
  (scoresOn_cons decoded623 (MostafaFinal.strict_of_compact code623 adj623 witness623
    scaled623 2 adjChecked623.symm bfs623 scores623 margin623)
  (scoresOn_nil 4)))))))))))))

end Orbit4At612N12
