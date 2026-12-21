/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At636N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 636 through 647. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At636N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code636 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 3, 6].get⟩

private def adj636 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 9, 14], [2, 4], [3, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness636 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled636 : Vector Nat 15 := #v[0, 26, 112, 67, 102, 98, 12, 1, 12, 38, 22, 6, 6, 22, 38]

private theorem bfs636 : bfsCheck 15 (adjData adj636) (witnessData witness636) = true := Eq.refl true

private theorem scores636 : scoresCheck 15 2 (witnessData witness636) scaled636.toList = true := Eq.refl true

private theorem margin636 : marginCheck 15 (adjData adj636) scaled636.toList = true := Eq.refl true

private def vertices636 : Vector code636.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code636.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code636.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code636.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code636.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code636.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code636.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code636.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code636.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code636.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code636.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code636.extra 4))⟩]

private def edges636 : List (code636.Vertex × code636.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code636.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code636.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code636.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code636.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code636.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code636.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code636.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code636.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code636.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code636.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code636.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code636.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code636.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code636.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code636.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code636.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code636.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code636.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code636.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code636.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code636.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code636.extra 4))⟩, Sum.inl 3)]

private theorem increasing636 : MostafaCompact.increasing (vertices636.toList.map (vertexKey code636)) = true := Eq.refl true

private theorem verticesChecked636 : (letI := codeOrder code636; vertexVector code636.Vertex) = vertices636 :=
  vertexVector_of_increasing code636 vertices636 increasing636

private theorem edgesChecked636 : ((orderedEdges code636) == edges636) = true := Eq.refl true

private theorem adjRaw636 : ((predecessorsFrom code636 vertices636 edges636).toList == adj636.toList) = true := Eq.refl true

private theorem adjChecked636 : (letI := codeOrder code636; indexedPredecessors code636.graph) = adj636 := by
  rw [← predecessorsFrom_eq, verticesChecked636, beq_iff_eq.mp edgesChecked636]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw636)

private theorem serial636 : serialCode code636 = [17, 288, 305, 547, 822] := Eq.refl [17, 288, 305, 547, 822]

private theorem decoded636 : decodeKey 4 [17, 288, 305, 547, 822] = some code636 := by
  rw [← serial636]
  exact decodeKey_serial code636 (by decide) (by decide +kernel)

private def code637 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 4, 5].get⟩

private def adj637 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 9], [5, 10, 14], [2, 4], [3, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness637 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (6, 2), (3, 2), (4, 2), (7, 2), (8, 2), (8, 2), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled637 : Vector Nat 15 := #v[0, 26, 118, 82, 94, 96, 22, 2, 2, 22, 31, 13, 4, 13, 31]

private theorem bfs637 : bfsCheck 15 (adjData adj637) (witnessData witness637) = true := Eq.refl true

private theorem scores637 : scoresCheck 15 2 (witnessData witness637) scaled637.toList = true := Eq.refl true

private theorem margin637 : marginCheck 15 (adjData adj637) scaled637.toList = true := Eq.refl true

private def vertices637 : Vector code637.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code637.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code637.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code637.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code637.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code637.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code637.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code637.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code637.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code637.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code637.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code637.extra 4))⟩]

private def edges637 : List (code637.Vertex × code637.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code637.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code637.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code637.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code637.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code637.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code637.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code637.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code637.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code637.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code637.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code637.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code637.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code637.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code637.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code637.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code637.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code637.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code637.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code637.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code637.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code637.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code637.extra 4))⟩, Sum.inl 3)]

private theorem increasing637 : MostafaCompact.increasing (vertices637.toList.map (vertexKey code637)) = true := Eq.refl true

private theorem verticesChecked637 : (letI := codeOrder code637; vertexVector code637.Vertex) = vertices637 :=
  vertexVector_of_increasing code637 vertices637 increasing637

private theorem edgesChecked637 : ((orderedEdges code637) == edges637) = true := Eq.refl true

private theorem adjRaw637 : ((predecessorsFrom code637 vertices637 edges637).toList == adj637.toList) = true := Eq.refl true

private theorem adjChecked637 : (letI := codeOrder code637; indexedPredecessors code637.graph) = adj637 := by
  rw [← predecessorsFrom_eq, verticesChecked637, beq_iff_eq.mp edgesChecked637]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw637)

private theorem serial637 : serialCode code637 = [17, 288, 305, 548, 821] := Eq.refl [17, 288, 305, 548, 821]

private theorem decoded637 : decodeKey 4 [17, 288, 305, 548, 821] = some code637 := by
  rw [← serial637]
  exact decodeKey_serial code637 (by decide) (by decide +kernel)

private def code638 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 5, 4].get⟩

private def adj638 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 10], [5, 11, 14], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [3, 9], [4, 12], [11, 13], [12, 14], [4, 13]]

private def witness638 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled638 : Vector Nat 15 := #v[0, 26, 120, 94, 82, 90, 31, 13, 4, 13, 31, 22, 2, 2, 22]

private theorem bfs638 : bfsCheck 15 (adjData adj638) (witnessData witness638) = true := Eq.refl true

private theorem scores638 : scoresCheck 15 2 (witnessData witness638) scaled638.toList = true := Eq.refl true

private theorem margin638 : marginCheck 15 (adjData adj638) scaled638.toList = true := Eq.refl true

private def vertices638 : Vector code638.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code638.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code638.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code638.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code638.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code638.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code638.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code638.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code638.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code638.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code638.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code638.extra 4))⟩]

private def edges638 : List (code638.Vertex × code638.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code638.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code638.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code638.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code638.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code638.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code638.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code638.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code638.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code638.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code638.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code638.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code638.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code638.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code638.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code638.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code638.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code638.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code638.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code638.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code638.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code638.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code638.extra 4))⟩, Sum.inl 3)]

private theorem increasing638 : MostafaCompact.increasing (vertices638.toList.map (vertexKey code638)) = true := Eq.refl true

private theorem verticesChecked638 : (letI := codeOrder code638; vertexVector code638.Vertex) = vertices638 :=
  vertexVector_of_increasing code638 vertices638 increasing638

private theorem edgesChecked638 : ((orderedEdges code638) == edges638) = true := Eq.refl true

private theorem adjRaw638 : ((predecessorsFrom code638 vertices638 edges638).toList == adj638.toList) = true := Eq.refl true

private theorem adjChecked638 : (letI := codeOrder code638; indexedPredecessors code638.graph) = adj638 := by
  rw [← predecessorsFrom_eq, verticesChecked638, beq_iff_eq.mp edgesChecked638]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw638)

private theorem serial638 : serialCode code638 = [17, 288, 305, 549, 820] := Eq.refl [17, 288, 305, 549, 820]

private theorem decoded638 : decodeKey 4 [17, 288, 305, 549, 820] = some code638 := by
  rw [← serial638]
  exact decodeKey_serial code638 (by decide) (by decide +kernel)

private def code639 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 1, 6, 3].get⟩

private def adj639 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 14], [5, 11, 13], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 14], [4, 12], [11, 13], [4, 12], [3, 10]]

private def witness639 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 2), (1, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 2), (7, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 2), (5, 1)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1), (6, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 2), (1, 1), (0, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (0, 1)]]

private def scaled639 : Vector Nat 15 := #v[0, 26, 118, 102, 67, 80, 38, 22, 6, 6, 22, 12, 1, 12, 38]

private theorem bfs639 : bfsCheck 15 (adjData adj639) (witnessData witness639) = true := Eq.refl true

private theorem scores639 : scoresCheck 15 2 (witnessData witness639) scaled639.toList = true := Eq.refl true

private theorem margin639 : marginCheck 15 (adjData adj639) scaled639.toList = true := Eq.refl true

private def vertices639 : Vector code639.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code639.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code639.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code639.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code639.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code639.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code639.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code639.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code639.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code639.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code639.extra 4))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code639.extra 3))⟩]

private def edges639 : List (code639.Vertex × code639.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code639.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code639.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code639.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code639.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code639.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code639.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code639.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code639.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code639.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code639.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code639.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code639.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code639.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code639.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code639.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code639.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code639.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code639.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code639.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code639.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code639.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code639.extra 4))⟩, Sum.inl 3)]

private theorem increasing639 : MostafaCompact.increasing (vertices639.toList.map (vertexKey code639)) = true := Eq.refl true

private theorem verticesChecked639 : (letI := codeOrder code639; vertexVector code639.Vertex) = vertices639 :=
  vertexVector_of_increasing code639 vertices639 increasing639

private theorem edgesChecked639 : ((orderedEdges code639) == edges639) = true := Eq.refl true

private theorem adjRaw639 : ((predecessorsFrom code639 vertices639 edges639).toList == adj639.toList) = true := Eq.refl true

private theorem adjChecked639 : (letI := codeOrder code639; indexedPredecessors code639.graph) = adj639 := by
  rw [← predecessorsFrom_eq, verticesChecked639, beq_iff_eq.mp edgesChecked639]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw639)

private theorem serial639 : serialCode code639 = [17, 288, 305, 550, 819] := Eq.refl [17, 288, 305, 550, 819]

private theorem decoded639 : decodeKey 4 [17, 288, 305, 550, 819] = some code639 := by
  rw [← serial639]
  exact decodeKey_serial code639 (by decide) (by decide +kernel)

private def code640 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 2, 3, 5].get⟩

private def adj640 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 10, 14], [2, 6], [4, 5], [3, 8], [7, 9], [3, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness640 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (7, 2), (3, 2), (5, 2), (4, 2), (8, 2), (9, 4), (8, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 2), (7, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled640 : Vector Nat 15 := #v[0, 52, 224, 134, 188, 196, 192, 24, 2, 24, 62, 26, 8, 26, 62]

private theorem bfs640 : bfsCheck 15 (adjData adj640) (witnessData witness640) = true := Eq.refl true

private theorem scores640 : scoresCheck 15 4 (witnessData witness640) scaled640.toList = true := Eq.refl true

private theorem margin640 : marginCheck 15 (adjData adj640) scaled640.toList = true := Eq.refl true

private def vertices640 : Vector code640.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code640.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code640.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code640.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code640.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code640.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code640.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code640.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code640.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code640.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code640.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code640.extra 4))⟩]

private def edges640 : List (code640.Vertex × code640.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code640.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code640.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code640.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code640.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code640.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code640.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code640.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code640.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code640.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code640.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code640.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code640.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code640.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code640.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code640.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code640.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code640.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code640.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code640.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code640.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code640.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code640.extra 4))⟩, Sum.inl 3)]

private theorem increasing640 : MostafaCompact.increasing (vertices640.toList.map (vertexKey code640)) = true := Eq.refl true

private theorem verticesChecked640 : (letI := codeOrder code640; vertexVector code640.Vertex) = vertices640 :=
  vertexVector_of_increasing code640 vertices640 increasing640

private theorem edgesChecked640 : ((orderedEdges code640) == edges640) = true := Eq.refl true

private theorem adjRaw640 : ((predecessorsFrom code640 vertices640 edges640).toList == adj640.toList) = true := Eq.refl true

private theorem adjChecked640 : (letI := codeOrder code640; indexedPredecessors code640.graph) = adj640 := by
  rw [← predecessorsFrom_eq, verticesChecked640, beq_iff_eq.mp edgesChecked640]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw640)

private theorem serial640 : serialCode code640 = [17, 288, 306, 547, 821] := Eq.refl [17, 288, 306, 547, 821]

private theorem decoded640 : decodeKey 4 [17, 288, 306, 547, 821] = some code640 := by
  rw [← serial640]
  exact decodeKey_serial code640 (by decide) (by decide +kernel)

private def code641 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 2, 4, 4].get⟩

private def adj641 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 10], [6, 11, 14], [2, 6], [4, 5], [3, 8], [7, 9], [8, 10], [3, 9], [4, 12], [11, 13], [12, 14], [4, 13]]

private def witness641 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled641 : Vector Nat 15 := #v[0, 13, 59, 41, 41, 48, 45, 11, 1, 1, 11, 11, 1, 1, 11]

private theorem bfs641 : bfsCheck 15 (adjData adj641) (witnessData witness641) = true := Eq.refl true

private theorem scores641 : scoresCheck 15 1 (witnessData witness641) scaled641.toList = true := Eq.refl true

private theorem margin641 : marginCheck 15 (adjData adj641) scaled641.toList = true := Eq.refl true

private def vertices641 : Vector code641.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code641.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code641.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code641.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code641.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code641.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code641.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code641.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code641.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code641.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code641.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code641.extra 4))⟩]

private def edges641 : List (code641.Vertex × code641.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code641.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code641.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code641.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code641.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code641.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code641.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code641.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code641.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code641.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code641.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code641.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code641.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code641.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code641.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code641.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code641.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code641.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code641.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code641.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code641.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code641.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code641.extra 4))⟩, Sum.inl 3)]

private theorem increasing641 : MostafaCompact.increasing (vertices641.toList.map (vertexKey code641)) = true := Eq.refl true

private theorem verticesChecked641 : (letI := codeOrder code641; vertexVector code641.Vertex) = vertices641 :=
  vertexVector_of_increasing code641 vertices641 increasing641

private theorem edgesChecked641 : ((orderedEdges code641) == edges641) = true := Eq.refl true

private theorem adjRaw641 : ((predecessorsFrom code641 vertices641 edges641).toList == adj641.toList) = true := Eq.refl true

private theorem adjChecked641 : (letI := codeOrder code641; indexedPredecessors code641.graph) = adj641 := by
  rw [← predecessorsFrom_eq, verticesChecked641, beq_iff_eq.mp edgesChecked641]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw641)

private theorem serial641 : serialCode code641 = [17, 288, 306, 548, 820] := Eq.refl [17, 288, 306, 548, 820]

private theorem decoded641 : decodeKey 4 [17, 288, 306, 548, 820] = some code641 := by
  rw [← serial641]
  exact decodeKey_serial code641 (by decide) (by decide +kernel)

private def code642 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 2, 5, 3].get⟩

private def adj642 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 11], [6, 12, 14], [2, 6], [4, 5], [3, 8], [7, 9], [8, 10], [9, 11], [3, 10], [4, 13], [12, 14], [4, 13]]

private def witness642 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (7, 1), (8, 2), (7, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (7, 2), (5, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 2), (9, 4), (8, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (6, 1), (4, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (5, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled642 : Vector Nat 15 := #v[0, 52, 240, 188, 134, 180, 160, 62, 26, 8, 26, 62, 24, 2, 24]

private theorem bfs642 : bfsCheck 15 (adjData adj642) (witnessData witness642) = true := Eq.refl true

private theorem scores642 : scoresCheck 15 4 (witnessData witness642) scaled642.toList = true := Eq.refl true

private theorem margin642 : marginCheck 15 (adjData adj642) scaled642.toList = true := Eq.refl true

private def vertices642 : Vector code642.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code642.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code642.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code642.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code642.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code642.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code642.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code642.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code642.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code642.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code642.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code642.extra 4))⟩]

private def edges642 : List (code642.Vertex × code642.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code642.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code642.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code642.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code642.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code642.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code642.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code642.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code642.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code642.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code642.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code642.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code642.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code642.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code642.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code642.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code642.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code642.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code642.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code642.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code642.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code642.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code642.extra 4))⟩, Sum.inl 3)]

private theorem increasing642 : MostafaCompact.increasing (vertices642.toList.map (vertexKey code642)) = true := Eq.refl true

private theorem verticesChecked642 : (letI := codeOrder code642; vertexVector code642.Vertex) = vertices642 :=
  vertexVector_of_increasing code642 vertices642 increasing642

private theorem edgesChecked642 : ((orderedEdges code642) == edges642) = true := Eq.refl true

private theorem adjRaw642 : ((predecessorsFrom code642 vertices642 edges642).toList == adj642.toList) = true := Eq.refl true

private theorem adjChecked642 : (letI := codeOrder code642; indexedPredecessors code642.graph) = adj642 := by
  rw [← predecessorsFrom_eq, verticesChecked642, beq_iff_eq.mp edgesChecked642]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw642)

private theorem serial642 : serialCode code642 = [17, 288, 306, 549, 819] := Eq.refl [17, 288, 306, 549, 819]

private theorem decoded642 : decodeKey 4 [17, 288, 306, 549, 819] = some code642 := by
  rw [← serial642]
  exact decodeKey_serial code642 (by decide) (by decide +kernel)

private def code643 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 3, 3, 4].get⟩

private def adj643 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 10], [7, 11, 14], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [3, 9], [4, 12], [11, 13], [12, 14], [4, 13]]

private def witness643 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 2), (4, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (7, 2), (4, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (7, 1), (2, 1), (5, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (7, 1), (2, 1), (5, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled643 : Vector Nat 15 := #v[0, 26, 112, 67, 82, 98, 96, 90, 12, 1, 12, 22, 2, 2, 22]

private theorem bfs643 : bfsCheck 15 (adjData adj643) (witnessData witness643) = true := Eq.refl true

private theorem scores643 : scoresCheck 15 2 (witnessData witness643) scaled643.toList = true := Eq.refl true

private theorem margin643 : marginCheck 15 (adjData adj643) scaled643.toList = true := Eq.refl true

private def vertices643 : Vector code643.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code643.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code643.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code643.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code643.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code643.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code643.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code643.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code643.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code643.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code643.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code643.extra 4))⟩]

private def edges643 : List (code643.Vertex × code643.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code643.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code643.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code643.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code643.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code643.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code643.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code643.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code643.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code643.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code643.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code643.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code643.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code643.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code643.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code643.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code643.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code643.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code643.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code643.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code643.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code643.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code643.extra 4))⟩, Sum.inl 3)]

private theorem increasing643 : MostafaCompact.increasing (vertices643.toList.map (vertexKey code643)) = true := Eq.refl true

private theorem verticesChecked643 : (letI := codeOrder code643; vertexVector code643.Vertex) = vertices643 :=
  vertexVector_of_increasing code643 vertices643 increasing643

private theorem edgesChecked643 : ((orderedEdges code643) == edges643) = true := Eq.refl true

private theorem adjRaw643 : ((predecessorsFrom code643 vertices643 edges643).toList == adj643.toList) = true := Eq.refl true

private theorem adjChecked643 : (letI := codeOrder code643; indexedPredecessors code643.graph) = adj643 := by
  rw [← predecessorsFrom_eq, verticesChecked643, beq_iff_eq.mp edgesChecked643]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw643)

private theorem serial643 : serialCode code643 = [17, 288, 307, 547, 820] := Eq.refl [17, 288, 307, 547, 820]

private theorem decoded643 : decodeKey 4 [17, 288, 307, 547, 820] = some code643 := by
  rw [← serial643]
  exact decodeKey_serial code643 (by decide) (by decide +kernel)

private def code644 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 3, 4, 3].get⟩

private def adj644 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 11], [7, 12, 14], [2, 6], [5, 7], [4, 6], [3, 9], [8, 10], [9, 11], [3, 10], [4, 13], [12, 14], [4, 13]]

private def witness644 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (6, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (8, 2), (9, 2), (9, 2), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled644 : Vector Nat 15 := #v[0, 26, 118, 82, 67, 96, 90, 80, 22, 2, 2, 22, 12, 1, 12]

private theorem bfs644 : bfsCheck 15 (adjData adj644) (witnessData witness644) = true := Eq.refl true

private theorem scores644 : scoresCheck 15 2 (witnessData witness644) scaled644.toList = true := Eq.refl true

private theorem margin644 : marginCheck 15 (adjData adj644) scaled644.toList = true := Eq.refl true

private def vertices644 : Vector code644.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code644.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code644.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code644.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code644.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code644.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code644.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code644.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code644.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code644.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code644.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code644.extra 4))⟩]

private def edges644 : List (code644.Vertex × code644.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code644.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code644.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code644.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code644.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code644.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code644.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code644.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code644.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code644.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code644.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code644.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code644.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code644.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code644.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code644.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code644.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code644.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code644.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code644.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code644.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code644.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code644.extra 4))⟩, Sum.inl 3)]

private theorem increasing644 : MostafaCompact.increasing (vertices644.toList.map (vertexKey code644)) = true := Eq.refl true

private theorem verticesChecked644 : (letI := codeOrder code644; vertexVector code644.Vertex) = vertices644 :=
  vertexVector_of_increasing code644 vertices644 increasing644

private theorem edgesChecked644 : ((orderedEdges code644) == edges644) = true := Eq.refl true

private theorem adjRaw644 : ((predecessorsFrom code644 vertices644 edges644).toList == adj644.toList) = true := Eq.refl true

private theorem adjChecked644 : (letI := codeOrder code644; indexedPredecessors code644.graph) = adj644 := by
  rw [← predecessorsFrom_eq, verticesChecked644, beq_iff_eq.mp edgesChecked644]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw644)

private theorem serial644 : serialCode code644 = [17, 288, 307, 548, 819] := Eq.refl [17, 288, 307, 548, 819]

private theorem decoded644 : decodeKey 4 [17, 288, 307, 548, 819] = some code644 := by
  rw [← serial644]
  exact decodeKey_serial code644 (by decide) (by decide +kernel)

private def code645 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 4, 3, 3].get⟩

private def adj645 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 9, 11], [8, 12, 14], [2, 6], [5, 7], [6, 8], [4, 7], [3, 10], [9, 11], [3, 10], [4, 13], [12, 14], [4, 13]]

private def witness645 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 2), (4, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 2), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (8, 1), (9, 2), (8, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (8, 2), (4, 2), (5, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (9, 2), (10, 4), (9, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (8, 1), (9, 2), (8, 1)], #v[(8, 1), (7, 1), (6, 1), (7, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (8, 2), (2, 2), (6, 2), (5, 2), (4, 2), (3, 2), (9, 2), (10, 4), (9, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (7, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled645 : Vector Nat 15 := #v[0, 52, 224, 134, 134, 196, 192, 180, 160, 24, 2, 24, 24, 2, 24]

private theorem bfs645 : bfsCheck 15 (adjData adj645) (witnessData witness645) = true := Eq.refl true

private theorem scores645 : scoresCheck 15 4 (witnessData witness645) scaled645.toList = true := Eq.refl true

private theorem margin645 : marginCheck 15 (adjData adj645) scaled645.toList = true := Eq.refl true

private def vertices645 : Vector code645.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code645.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code645.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code645.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code645.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code645.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code645.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code645.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code645.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code645.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code645.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code645.extra 4))⟩]

private def edges645 : List (code645.Vertex × code645.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code645.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code645.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code645.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code645.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code645.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code645.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code645.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code645.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code645.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code645.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code645.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code645.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code645.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code645.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code645.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code645.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code645.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code645.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code645.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code645.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code645.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code645.extra 4))⟩, Sum.inl 3)]

private theorem increasing645 : MostafaCompact.increasing (vertices645.toList.map (vertexKey code645)) = true := Eq.refl true

private theorem verticesChecked645 : (letI := codeOrder code645; vertexVector code645.Vertex) = vertices645 :=
  vertexVector_of_increasing code645 vertices645 increasing645

private theorem edgesChecked645 : ((orderedEdges code645) == edges645) = true := Eq.refl true

private theorem adjRaw645 : ((predecessorsFrom code645 vertices645 edges645).toList == adj645.toList) = true := Eq.refl true

private theorem adjChecked645 : (letI := codeOrder code645; indexedPredecessors code645.graph) = adj645 := by
  rw [← predecessorsFrom_eq, verticesChecked645, beq_iff_eq.mp edgesChecked645]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw645)

private theorem serial645 : serialCode code645 = [17, 288, 308, 547, 819] := Eq.refl [17, 288, 308, 547, 819]

private theorem decoded645 : decodeKey 4 [17, 288, 308, 547, 819] = some code645 := by
  rw [← serial645]
  exact decodeKey_serial code645 (by decide) (by decide +kernel)

private def code646 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 1, 1, 3, 5].get⟩

private def adj646 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 9], [2, 3], [6, 10, 14], [2, 5], [3, 8], [7, 9], [3, 8], [5, 11], [10, 12], [11, 13], [12, 14], [5, 13]]

private def witness646 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (7, 2), (6, 2), (3, 2), (4, 2), (8, 2), (9, 4), (8, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled646 : Vector Nat 15 := #v[0, 52, 236, 134, 160, 188, 192, 24, 2, 24, 62, 26, 8, 26, 62]

private theorem bfs646 : bfsCheck 15 (adjData adj646) (witnessData witness646) = true := Eq.refl true

private theorem scores646 : scoresCheck 15 4 (witnessData witness646) scaled646.toList = true := Eq.refl true

private theorem margin646 : marginCheck 15 (adjData adj646) scaled646.toList = true := Eq.refl true

private def vertices646 : Vector code646.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code646.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code646.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code646.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code646.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code646.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code646.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code646.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code646.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code646.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code646.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code646.extra 4))⟩]

private def edges646 : List (code646.Vertex × code646.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code646.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code646.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code646.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code646.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code646.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code646.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code646.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code646.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code646.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code646.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code646.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code646.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code646.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code646.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code646.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code646.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code646.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code646.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code646.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code646.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code646.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code646.extra 4))⟩, Sum.inl 3)]

private theorem increasing646 : MostafaCompact.increasing (vertices646.toList.map (vertexKey code646)) = true := Eq.refl true

private theorem verticesChecked646 : (letI := codeOrder code646; vertexVector code646.Vertex) = vertices646 :=
  vertexVector_of_increasing code646 vertices646 increasing646

private theorem edgesChecked646 : ((orderedEdges code646) == edges646) = true := Eq.refl true

private theorem adjRaw646 : ((predecessorsFrom code646 vertices646 edges646).toList == adj646.toList) = true := Eq.refl true

private theorem adjChecked646 : (letI := codeOrder code646; indexedPredecessors code646.graph) = adj646 := by
  rw [← predecessorsFrom_eq, verticesChecked646, beq_iff_eq.mp edgesChecked646]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw646)

private theorem serial646 : serialCode code646 = [17, 289, 305, 547, 821] := Eq.refl [17, 289, 305, 547, 821]

private theorem decoded646 : decodeKey 4 [17, 289, 305, 547, 821] = some code646 := by
  rw [← serial646]
  exact decodeKey_serial code646 (by decide) (by decide +kernel)

private def code647 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 1, 1, 4, 4].get⟩

private def adj647 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 4, 6], [4, 7, 10], [2, 3], [6, 11, 14], [2, 5], [3, 8], [7, 9], [8, 10], [3, 9], [5, 12], [11, 13], [12, 14], [5, 13]]

private def witness647 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled647 : Vector Nat 15 := #v[0, 13, 60, 41, 45, 41, 45, 11, 1, 1, 11, 11, 1, 1, 11]

private theorem bfs647 : bfsCheck 15 (adjData adj647) (witnessData witness647) = true := Eq.refl true

private theorem scores647 : scoresCheck 15 1 (witnessData witness647) scaled647.toList = true := Eq.refl true

private theorem margin647 : marginCheck 15 (adjData adj647) scaled647.toList = true := Eq.refl true

private def vertices647 : Vector code647.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code647.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code647.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code647.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code647.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code647.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code647.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code647.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code647.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code647.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code647.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code647.extra 4))⟩]

private def edges647 : List (code647.Vertex × code647.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code647.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code647.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code647.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code647.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code647.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code647.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code647.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code647.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code647.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code647.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code647.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code647.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code647.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code647.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code647.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code647.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code647.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code647.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code647.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code647.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code647.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code647.extra 4))⟩, Sum.inl 3)]

private theorem increasing647 : MostafaCompact.increasing (vertices647.toList.map (vertexKey code647)) = true := Eq.refl true

private theorem verticesChecked647 : (letI := codeOrder code647; vertexVector code647.Vertex) = vertices647 :=
  vertexVector_of_increasing code647 vertices647 increasing647

private theorem edgesChecked647 : ((orderedEdges code647) == edges647) = true := Eq.refl true

private theorem adjRaw647 : ((predecessorsFrom code647 vertices647 edges647).toList == adj647.toList) = true := Eq.refl true

private theorem adjChecked647 : (letI := codeOrder code647; indexedPredecessors code647.graph) = adj647 := by
  rw [← predecessorsFrom_eq, verticesChecked647, beq_iff_eq.mp edgesChecked647]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw647)

private theorem serial647 : serialCode code647 = [17, 289, 305, 548, 820] := Eq.refl [17, 289, 305, 548, 820]

private theorem decoded647 : decodeKey 4 [17, 289, 305, 548, 820] = some code647 := by
  rw [← serial647]
  exact decodeKey_serial code647 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 636).take 12 = [[17, 288, 305, 547, 822], [17, 288, 305, 548, 821], [17, 288, 305, 549, 820], [17, 288, 305, 550, 819], [17, 288, 306, 547, 821], [17, 288, 306, 548, 820], [17, 288, 306, 549, 819], [17, 288, 307, 547, 820], [17, 288, 307, 548, 819], [17, 288, 308, 547, 819], [17, 289, 305, 547, 821], [17, 289, 305, 548, 820]] :=
  Eq.refl [[17, 288, 305, 547, 822], [17, 288, 305, 548, 821], [17, 288, 305, 549, 820], [17, 288, 305, 550, 819], [17, 288, 306, 547, 821], [17, 288, 306, 548, 820], [17, 288, 306, 549, 819], [17, 288, 307, 547, 820], [17, 288, 307, 548, 819], [17, 288, 308, 547, 819], [17, 289, 305, 547, 821], [17, 289, 305, 548, 820]]

theorem slice636 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 636 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded636 (MostafaFinal.strict_of_compact code636 adj636 witness636
    scaled636 2 adjChecked636.symm bfs636 scores636 margin636)
  (scoresOn_cons decoded637 (MostafaFinal.strict_of_compact code637 adj637 witness637
    scaled637 2 adjChecked637.symm bfs637 scores637 margin637)
  (scoresOn_cons decoded638 (MostafaFinal.strict_of_compact code638 adj638 witness638
    scaled638 2 adjChecked638.symm bfs638 scores638 margin638)
  (scoresOn_cons decoded639 (MostafaFinal.strict_of_compact code639 adj639 witness639
    scaled639 2 adjChecked639.symm bfs639 scores639 margin639)
  (scoresOn_cons decoded640 (MostafaFinal.strict_of_compact code640 adj640 witness640
    scaled640 4 adjChecked640.symm bfs640 scores640 margin640)
  (scoresOn_cons decoded641 (MostafaFinal.strict_of_compact code641 adj641 witness641
    scaled641 1 adjChecked641.symm bfs641 scores641 margin641)
  (scoresOn_cons decoded642 (MostafaFinal.strict_of_compact code642 adj642 witness642
    scaled642 4 adjChecked642.symm bfs642 scores642 margin642)
  (scoresOn_cons decoded643 (MostafaFinal.strict_of_compact code643 adj643 witness643
    scaled643 2 adjChecked643.symm bfs643 scores643 margin643)
  (scoresOn_cons decoded644 (MostafaFinal.strict_of_compact code644 adj644 witness644
    scaled644 2 adjChecked644.symm bfs644 scores644 margin644)
  (scoresOn_cons decoded645 (MostafaFinal.strict_of_compact code645 adj645 witness645
    scaled645 4 adjChecked645.symm bfs645 scores645 margin645)
  (scoresOn_cons decoded646 (MostafaFinal.strict_of_compact code646 adj646 witness646
    scaled646 4 adjChecked646.symm bfs646 scores646 margin646)
  (scoresOn_cons decoded647 (MostafaFinal.strict_of_compact code647 adj647 witness647
    scaled647 1 adjChecked647.symm bfs647 scores647 margin647)
  (scoresOn_nil 4)))))))))))))

end Orbit4At636N12
