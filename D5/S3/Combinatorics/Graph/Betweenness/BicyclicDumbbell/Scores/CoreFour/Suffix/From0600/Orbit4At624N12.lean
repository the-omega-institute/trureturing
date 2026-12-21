/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At624N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 624 through 635. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At624N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code624 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 1, 4, 5].get⟩

private def adj624 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 6, 9], [1, 2], [5, 10, 14], [1, 4], [2, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness624 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (7, 2), (6, 2), (3, 2), (4, 2), (8, 2), (9, 2), (9, 2), (8, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (2, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled624 : Vector Nat 15 := #v[0, 110, 82, 90, 94, 96, 22, 2, 2, 22, 31, 13, 4, 13, 31]

private theorem bfs624 : bfsCheck 15 (adjData adj624) (witnessData witness624) = true := Eq.refl true

private theorem scores624 : scoresCheck 15 2 (witnessData witness624) scaled624.toList = true := Eq.refl true

private theorem margin624 : marginCheck 15 (adjData adj624) scaled624.toList = true := Eq.refl true

private def vertices624 : Vector code624.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code624.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code624.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code624.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code624.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code624.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code624.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code624.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code624.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code624.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code624.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code624.extra 4))⟩]

private def edges624 : List (code624.Vertex × code624.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code624.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code624.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code624.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code624.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code624.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code624.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code624.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code624.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code624.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code624.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code624.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code624.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code624.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code624.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code624.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code624.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code624.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code624.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code624.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code624.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code624.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code624.extra 4))⟩, Sum.inl 3)]

private theorem increasing624 : MostafaCompact.increasing (vertices624.toList.map (vertexKey code624)) = true := Eq.refl true

private theorem verticesChecked624 : (letI := codeOrder code624; vertexVector code624.Vertex) = vertices624 :=
  vertexVector_of_increasing code624 vertices624 increasing624

private theorem edgesChecked624 : ((orderedEdges code624) == edges624) = true := Eq.refl true

private theorem adjRaw624 : ((predecessorsFrom code624 vertices624 edges624).toList == adj624.toList) = true := Eq.refl true

private theorem adjChecked624 : (letI := codeOrder code624; indexedPredecessors code624.graph) = adj624 := by
  rw [← predecessorsFrom_eq, verticesChecked624, beq_iff_eq.mp edgesChecked624]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw624)

private theorem serial624 : serialCode code624 = [16, 289, 305, 548, 821] := Eq.refl [16, 289, 305, 548, 821]

private theorem decoded624 : decodeKey 4 [16, 289, 305, 548, 821] = some code624 := by
  rw [← serial624]
  exact decodeKey_serial code624 (by decide) (by decide +kernel)

private def code625 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 2, 3, 5].get⟩

private def adj625 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 7, 9], [1, 2], [6, 10, 14], [1, 6], [4, 5], [2, 8], [7, 9], [2, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness625 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 2), (1, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 2), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (7, 2), (5, 2), (6, 2), (1, 1), (0, 1), (1, 1), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 2), (1, 1), (0, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (2, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (8, 2), (7, 2), (3, 2), (5, 2), (4, 2), (9, 2), (10, 4), (9, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (2, 1), (4, 1), (3, 1), (8, 1), (9, 2), (8, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 2), (7, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled625 : Vector Nat 15 := #v[0, 212, 134, 160, 188, 196, 192, 24, 2, 24, 62, 26, 8, 26, 62]

private theorem bfs625 : bfsCheck 15 (adjData adj625) (witnessData witness625) = true := Eq.refl true

private theorem scores625 : scoresCheck 15 4 (witnessData witness625) scaled625.toList = true := Eq.refl true

private theorem margin625 : marginCheck 15 (adjData adj625) scaled625.toList = true := Eq.refl true

private def vertices625 : Vector code625.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code625.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code625.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code625.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code625.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code625.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code625.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code625.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code625.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code625.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code625.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code625.extra 4))⟩]

private def edges625 : List (code625.Vertex × code625.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code625.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code625.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code625.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code625.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code625.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code625.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code625.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code625.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code625.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code625.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code625.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code625.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code625.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code625.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code625.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code625.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code625.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code625.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code625.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code625.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code625.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code625.extra 4))⟩, Sum.inl 3)]

private theorem increasing625 : MostafaCompact.increasing (vertices625.toList.map (vertexKey code625)) = true := Eq.refl true

private theorem verticesChecked625 : (letI := codeOrder code625; vertexVector code625.Vertex) = vertices625 :=
  vertexVector_of_increasing code625 vertices625 increasing625

private theorem edgesChecked625 : ((orderedEdges code625) == edges625) = true := Eq.refl true

private theorem adjRaw625 : ((predecessorsFrom code625 vertices625 edges625).toList == adj625.toList) = true := Eq.refl true

private theorem adjChecked625 : (letI := codeOrder code625; indexedPredecessors code625.graph) = adj625 := by
  rw [← predecessorsFrom_eq, verticesChecked625, beq_iff_eq.mp edgesChecked625]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw625)

private theorem serial625 : serialCode code625 = [16, 289, 306, 547, 821] := Eq.refl [16, 289, 306, 547, 821]

private theorem decoded625 : decodeKey 4 [16, 289, 306, 547, 821] = some code625 := by
  rw [← serial625]
  exact decodeKey_serial code625 (by decide) (by decide +kernel)

private def code626 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 2, 4, 4].get⟩

private def adj626 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 7, 10], [1, 2], [6, 11, 14], [1, 6], [4, 5], [2, 8], [7, 9], [8, 10], [2, 9], [4, 12], [11, 13], [12, 14], [4, 13]]

private def witness626 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (7, 1), (5, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (7, 1), (5, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (2, 1), (4, 1), (3, 1), (8, 1), (9, 1), (9, 1), (8, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (2, 1), (4, 1), (3, 1), (8, 1), (9, 1), (9, 1), (8, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled626 : Vector Nat 15 := #v[0, 55, 41, 45, 41, 48, 45, 11, 1, 1, 11, 11, 1, 1, 11]

private theorem bfs626 : bfsCheck 15 (adjData adj626) (witnessData witness626) = true := Eq.refl true

private theorem scores626 : scoresCheck 15 1 (witnessData witness626) scaled626.toList = true := Eq.refl true

private theorem margin626 : marginCheck 15 (adjData adj626) scaled626.toList = true := Eq.refl true

private def vertices626 : Vector code626.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code626.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code626.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code626.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code626.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code626.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code626.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code626.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code626.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code626.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code626.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code626.extra 4))⟩]

private def edges626 : List (code626.Vertex × code626.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code626.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code626.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code626.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code626.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code626.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code626.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code626.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code626.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code626.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code626.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code626.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code626.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code626.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code626.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code626.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code626.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code626.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code626.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code626.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code626.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code626.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code626.extra 4))⟩, Sum.inl 3)]

private theorem increasing626 : MostafaCompact.increasing (vertices626.toList.map (vertexKey code626)) = true := Eq.refl true

private theorem verticesChecked626 : (letI := codeOrder code626; vertexVector code626.Vertex) = vertices626 :=
  vertexVector_of_increasing code626 vertices626 increasing626

private theorem edgesChecked626 : ((orderedEdges code626) == edges626) = true := Eq.refl true

private theorem adjRaw626 : ((predecessorsFrom code626 vertices626 edges626).toList == adj626.toList) = true := Eq.refl true

private theorem adjChecked626 : (letI := codeOrder code626; indexedPredecessors code626.graph) = adj626 := by
  rw [← predecessorsFrom_eq, verticesChecked626, beq_iff_eq.mp edgesChecked626]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw626)

private theorem serial626 : serialCode code626 = [16, 289, 306, 548, 820] := Eq.refl [16, 289, 306, 548, 820]

private theorem decoded626 : decodeKey 4 [16, 289, 306, 548, 820] = some code626 := by
  rw [← serial626]
  exact decodeKey_serial code626 (by decide) (by decide +kernel)

private def code627 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 2, 5, 3].get⟩

private def adj627 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 7, 11], [1, 2], [6, 12, 14], [1, 6], [4, 5], [2, 8], [7, 9], [8, 10], [9, 11], [2, 10], [4, 13], [12, 14], [4, 13]]

private def witness627 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (2, 1), (1, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (1, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (7, 1), (5, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (8, 1), (9, 2), (8, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (8, 2), (6, 2), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (9, 2), (10, 4), (9, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (7, 1), (5, 1), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (0, 1), (1, 1), (2, 2)], #v[(6, 2), (5, 2), (7, 2), (6, 2), (2, 2), (4, 2), (3, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled627 : Vector Nat 15 := #v[0, 220, 188, 192, 134, 180, 160, 62, 26, 8, 26, 62, 24, 2, 24]

private theorem bfs627 : bfsCheck 15 (adjData adj627) (witnessData witness627) = true := Eq.refl true

private theorem scores627 : scoresCheck 15 4 (witnessData witness627) scaled627.toList = true := Eq.refl true

private theorem margin627 : marginCheck 15 (adjData adj627) scaled627.toList = true := Eq.refl true

private def vertices627 : Vector code627.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code627.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code627.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code627.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code627.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code627.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code627.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code627.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code627.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code627.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code627.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code627.extra 4))⟩]

private def edges627 : List (code627.Vertex × code627.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code627.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code627.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code627.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code627.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code627.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code627.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code627.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code627.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code627.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code627.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code627.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code627.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code627.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code627.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code627.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code627.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code627.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code627.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code627.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code627.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code627.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code627.extra 4))⟩, Sum.inl 3)]

private theorem increasing627 : MostafaCompact.increasing (vertices627.toList.map (vertexKey code627)) = true := Eq.refl true

private theorem verticesChecked627 : (letI := codeOrder code627; vertexVector code627.Vertex) = vertices627 :=
  vertexVector_of_increasing code627 vertices627 increasing627

private theorem edgesChecked627 : ((orderedEdges code627) == edges627) = true := Eq.refl true

private theorem adjRaw627 : ((predecessorsFrom code627 vertices627 edges627).toList == adj627.toList) = true := Eq.refl true

private theorem adjChecked627 : (letI := codeOrder code627; indexedPredecessors code627.graph) = adj627 := by
  rw [← predecessorsFrom_eq, verticesChecked627, beq_iff_eq.mp edgesChecked627]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw627)

private theorem serial627 : serialCode code627 = [16, 289, 306, 549, 819] := Eq.refl [16, 289, 306, 549, 819]

private theorem decoded627 : decodeKey 4 [16, 289, 306, 549, 819] = some code627 := by
  rw [← serial627]
  exact decodeKey_serial code627 (by decide) (by decide +kernel)

private def code628 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 3, 3, 4].get⟩

private def adj628 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 8, 10], [1, 2], [7, 11, 14], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [2, 9], [4, 12], [11, 13], [12, 14], [4, 13]]

private def witness628 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (8, 2), (5, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (8, 1), (7, 1), (2, 1), (5, 1), (4, 1), (3, 1), (9, 1), (10, 2), (9, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (8, 1), (7, 1), (2, 1), (5, 1), (4, 1), (3, 1), (9, 1), (10, 2), (9, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled628 : Vector Nat 15 := #v[0, 106, 67, 80, 82, 98, 96, 90, 12, 1, 12, 22, 2, 2, 22]

private theorem bfs628 : bfsCheck 15 (adjData adj628) (witnessData witness628) = true := Eq.refl true

private theorem scores628 : scoresCheck 15 2 (witnessData witness628) scaled628.toList = true := Eq.refl true

private theorem margin628 : marginCheck 15 (adjData adj628) scaled628.toList = true := Eq.refl true

private def vertices628 : Vector code628.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code628.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code628.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code628.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code628.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code628.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code628.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code628.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code628.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code628.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code628.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code628.extra 4))⟩]

private def edges628 : List (code628.Vertex × code628.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code628.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code628.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code628.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code628.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code628.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code628.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code628.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code628.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code628.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code628.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code628.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code628.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code628.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code628.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code628.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code628.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code628.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code628.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code628.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code628.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code628.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code628.extra 4))⟩, Sum.inl 3)]

private theorem increasing628 : MostafaCompact.increasing (vertices628.toList.map (vertexKey code628)) = true := Eq.refl true

private theorem verticesChecked628 : (letI := codeOrder code628; vertexVector code628.Vertex) = vertices628 :=
  vertexVector_of_increasing code628 vertices628 increasing628

private theorem edgesChecked628 : ((orderedEdges code628) == edges628) = true := Eq.refl true

private theorem adjRaw628 : ((predecessorsFrom code628 vertices628 edges628).toList == adj628.toList) = true := Eq.refl true

private theorem adjChecked628 : (letI := codeOrder code628; indexedPredecessors code628.graph) = adj628 := by
  rw [← predecessorsFrom_eq, verticesChecked628, beq_iff_eq.mp edgesChecked628]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw628)

private theorem serial628 : serialCode code628 = [16, 289, 307, 547, 820] := Eq.refl [16, 289, 307, 547, 820]

private theorem decoded628 : decodeKey 4 [16, 289, 307, 547, 820] = some code628 := by
  rw [← serial628]
  exact decodeKey_serial code628 (by decide) (by decide +kernel)

private def code629 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 3, 4, 3].get⟩

private def adj629 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 8, 11], [1, 2], [7, 12, 14], [1, 6], [5, 7], [4, 6], [2, 9], [8, 10], [9, 11], [2, 10], [4, 13], [12, 14], [4, 13]]

private def witness629 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (6, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (0, 1), (3, 1), (2, 1), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (8, 1), (5, 1), (6, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (9, 1), (10, 2), (9, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (8, 1), (5, 1), (6, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1), (9, 1), (10, 2), (9, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (7, 1), (4, 1), (5, 1), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 1), (9, 1), (8, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (8, 2), (7, 2), (2, 2), (5, 2), (4, 2), (3, 2), (9, 2), (10, 2), (10, 2), (9, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (1, 1), (4, 1), (3, 1), (2, 1), (8, 1), (9, 1), (9, 1), (8, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled629 : Vector Nat 15 := #v[0, 110, 82, 90, 67, 96, 90, 80, 22, 2, 2, 22, 12, 1, 12]

private theorem bfs629 : bfsCheck 15 (adjData adj629) (witnessData witness629) = true := Eq.refl true

private theorem scores629 : scoresCheck 15 2 (witnessData witness629) scaled629.toList = true := Eq.refl true

private theorem margin629 : marginCheck 15 (adjData adj629) scaled629.toList = true := Eq.refl true

private def vertices629 : Vector code629.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code629.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code629.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code629.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code629.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code629.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code629.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code629.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code629.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code629.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code629.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code629.extra 4))⟩]

private def edges629 : List (code629.Vertex × code629.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code629.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code629.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code629.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code629.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code629.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code629.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code629.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code629.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code629.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code629.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code629.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code629.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code629.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code629.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code629.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code629.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code629.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code629.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code629.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code629.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code629.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code629.extra 4))⟩, Sum.inl 3)]

private theorem increasing629 : MostafaCompact.increasing (vertices629.toList.map (vertexKey code629)) = true := Eq.refl true

private theorem verticesChecked629 : (letI := codeOrder code629; vertexVector code629.Vertex) = vertices629 :=
  vertexVector_of_increasing code629 vertices629 increasing629

private theorem edgesChecked629 : ((orderedEdges code629) == edges629) = true := Eq.refl true

private theorem adjRaw629 : ((predecessorsFrom code629 vertices629 edges629).toList == adj629.toList) = true := Eq.refl true

private theorem adjChecked629 : (letI := codeOrder code629; indexedPredecessors code629.graph) = adj629 := by
  rw [← predecessorsFrom_eq, verticesChecked629, beq_iff_eq.mp edgesChecked629]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw629)

private theorem serial629 : serialCode code629 = [16, 289, 307, 548, 819] := Eq.refl [16, 289, 307, 548, 819]

private theorem decoded629 : decodeKey 4 [16, 289, 307, 548, 819] = some code629 := by
  rw [← serial629]
  exact decodeKey_serial code629 (by decide) (by decide +kernel)

private def code630 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 1, 4, 3, 3].get⟩

private def adj630 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [8, 12, 14], [1, 6], [5, 7], [6, 8], [4, 7], [2, 10], [9, 11], [2, 10], [4, 13], [12, 14], [4, 13]]

private def witness630 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 2), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (7, 1), (3, 1), (4, 1), (5, 1), (6, 1), (1, 1), (2, 2), (1, 1), (8, 1), (9, 2), (8, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 2), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (7, 1), (6, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (8, 1), (9, 2), (8, 1), (1, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (8, 1), (4, 1), (5, 1), (6, 1), (7, 1), (0, 1), (1, 1), (2, 2), (9, 1), (10, 2), (9, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (9, 2), (5, 2), (6, 2), (7, 2), (8, 2), (1, 1), (0, 1), (1, 1), (10, 2), (11, 4), (10, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (8, 1), (4, 1), (5, 1), (6, 1), (7, 1), (2, 2), (1, 1), (0, 1), (9, 1), (10, 2), (9, 1)], #v[(7, 1), (6, 1), (8, 1), (7, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (9, 1), (10, 2), (9, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (9, 2), (8, 2), (2, 2), (6, 2), (5, 2), (4, 2), (3, 2), (10, 2), (11, 4), (10, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (8, 1), (7, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (9, 1), (10, 2), (9, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled630 : Vector Nat 15 := #v[0, 212, 134, 160, 134, 196, 192, 180, 160, 24, 2, 24, 24, 2, 24]

private theorem bfs630 : bfsCheck 15 (adjData adj630) (witnessData witness630) = true := Eq.refl true

private theorem scores630 : scoresCheck 15 4 (witnessData witness630) scaled630.toList = true := Eq.refl true

private theorem margin630 : marginCheck 15 (adjData adj630) scaled630.toList = true := Eq.refl true

private def vertices630 : Vector code630.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code630.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code630.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code630.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code630.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code630.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code630.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code630.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code630.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code630.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code630.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code630.extra 4))⟩]

private def edges630 : List (code630.Vertex × code630.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code630.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code630.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code630.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code630.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code630.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code630.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code630.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code630.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code630.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code630.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code630.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code630.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code630.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code630.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code630.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code630.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code630.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code630.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code630.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code630.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code630.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code630.extra 4))⟩, Sum.inl 3)]

private theorem increasing630 : MostafaCompact.increasing (vertices630.toList.map (vertexKey code630)) = true := Eq.refl true

private theorem verticesChecked630 : (letI := codeOrder code630; vertexVector code630.Vertex) = vertices630 :=
  vertexVector_of_increasing code630 vertices630 increasing630

private theorem edgesChecked630 : ((orderedEdges code630) == edges630) = true := Eq.refl true

private theorem adjRaw630 : ((predecessorsFrom code630 vertices630 edges630).toList == adj630.toList) = true := Eq.refl true

private theorem adjChecked630 : (letI := codeOrder code630; indexedPredecessors code630.graph) = adj630 := by
  rw [← predecessorsFrom_eq, verticesChecked630, beq_iff_eq.mp edgesChecked630]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw630)

private theorem serial630 : serialCode code630 = [16, 289, 308, 547, 819] := Eq.refl [16, 289, 308, 547, 819]

private theorem decoded630 : decodeKey 4 [16, 289, 308, 547, 819] = some code630 := by
  rw [← serial630]
  exact decodeKey_serial code630 (by decide) (by decide +kernel)

private def code631 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 2, 2, 3, 4].get⟩

private def adj631 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 8, 10], [1, 5], [7, 11, 14], [2, 3], [1, 7], [4, 6], [2, 9], [8, 10], [2, 9], [4, 12], [11, 13], [12, 14], [4, 13]]

private def witness631 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (6, 1), (1, 1), (4, 1), (5, 1), (1, 1), (2, 2), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (6, 1), (4, 1), (0, 1), (5, 1), (2, 1), (1, 1), (7, 1), (8, 2), (7, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 1), (0, 1), (3, 1), (4, 1), (2, 1), (3, 2), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (7, 1), (2, 1), (5, 1), (6, 1), (0, 1), (1, 1), (2, 2), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (8, 2), (3, 2), (6, 2), (7, 2), (1, 1), (0, 1), (1, 1), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (7, 1), (2, 1), (5, 1), (6, 1), (2, 2), (1, 1), (0, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(5, 1), (4, 1), (7, 1), (5, 1), (1, 1), (6, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (8, 1), (6, 1), (2, 1), (7, 1), (4, 1), (3, 1), (9, 1), (10, 2), (9, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (8, 1), (6, 1), (2, 1), (7, 1), (4, 1), (3, 1), (9, 1), (10, 2), (9, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (7, 1), (5, 1), (1, 1), (6, 1), (3, 1), (2, 1), (8, 1), (9, 2), (8, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled631 : Vector Nat 15 := #v[0, 110, 67, 90, 82, 80, 96, 90, 12, 1, 12, 22, 2, 2, 22]

private theorem bfs631 : bfsCheck 15 (adjData adj631) (witnessData witness631) = true := Eq.refl true

private theorem scores631 : scoresCheck 15 2 (witnessData witness631) scaled631.toList = true := Eq.refl true

private theorem margin631 : marginCheck 15 (adjData adj631) scaled631.toList = true := Eq.refl true

private def vertices631 : Vector code631.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code631.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code631.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code631.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code631.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code631.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code631.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code631.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code631.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code631.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code631.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code631.extra 4))⟩]

private def edges631 : List (code631.Vertex × code631.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code631.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code631.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code631.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code631.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code631.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code631.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code631.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code631.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code631.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code631.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code631.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code631.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code631.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code631.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code631.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code631.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code631.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code631.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code631.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code631.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code631.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code631.extra 4))⟩, Sum.inl 3)]

private theorem increasing631 : MostafaCompact.increasing (vertices631.toList.map (vertexKey code631)) = true := Eq.refl true

private theorem verticesChecked631 : (letI := codeOrder code631; vertexVector code631.Vertex) = vertices631 :=
  vertexVector_of_increasing code631 vertices631 increasing631

private theorem edgesChecked631 : ((orderedEdges code631) == edges631) = true := Eq.refl true

private theorem adjRaw631 : ((predecessorsFrom code631 vertices631 edges631).toList == adj631.toList) = true := Eq.refl true

private theorem adjChecked631 : (letI := codeOrder code631; indexedPredecessors code631.graph) = adj631 := by
  rw [← predecessorsFrom_eq, verticesChecked631, beq_iff_eq.mp edgesChecked631]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw631)

private theorem serial631 : serialCode code631 = [16, 290, 306, 547, 820] := Eq.refl [16, 290, 306, 547, 820]

private theorem decoded631 : decodeKey 4 [16, 290, 306, 547, 820] = some code631 := by
  rw [← serial631]
  exact decodeKey_serial code631 (by decide) (by decide +kernel)

private def code632 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 2, 3, 3, 3].get⟩

private def adj632 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 9, 11], [1, 5], [8, 12, 14], [2, 3], [1, 7], [6, 8], [4, 7], [2, 10], [9, 11], [2, 10], [4, 13], [12, 14], [4, 13]]

private def witness632 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (7, 1), (1, 1), (4, 1), (5, 1), (6, 1), (1, 1), (2, 2), (1, 1), (8, 1), (9, 2), (8, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (7, 1), (5, 1), (0, 1), (6, 1), (3, 1), (2, 1), (1, 1), (8, 1), (9, 2), (8, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (6, 1), (0, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 2), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (6, 1), (4, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (7, 1), (8, 2), (7, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (8, 1), (2, 1), (5, 1), (6, 1), (7, 1), (0, 1), (1, 1), (2, 2), (9, 1), (10, 2), (9, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (9, 2), (3, 2), (6, 2), (7, 2), (8, 2), (1, 1), (0, 1), (1, 1), (10, 2), (11, 4), (10, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (8, 1), (2, 1), (5, 1), (6, 1), (7, 1), (2, 2), (1, 1), (0, 1), (9, 1), (10, 2), (9, 1)], #v[(6, 1), (5, 1), (8, 1), (6, 1), (1, 1), (7, 1), (4, 1), (3, 1), (2, 1), (9, 1), (10, 2), (9, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (9, 2), (7, 2), (2, 2), (8, 2), (5, 2), (4, 2), (3, 2), (10, 2), (11, 4), (10, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (8, 1), (6, 1), (1, 1), (7, 1), (4, 1), (3, 1), (2, 1), (9, 1), (10, 2), (9, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled632 : Vector Nat 15 := #v[0, 220, 134, 180, 134, 160, 192, 180, 160, 24, 2, 24, 24, 2, 24]

private theorem bfs632 : bfsCheck 15 (adjData adj632) (witnessData witness632) = true := Eq.refl true

private theorem scores632 : scoresCheck 15 4 (witnessData witness632) scaled632.toList = true := Eq.refl true

private theorem margin632 : marginCheck 15 (adjData adj632) scaled632.toList = true := Eq.refl true

private def vertices632 : Vector code632.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code632.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code632.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code632.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code632.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code632.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code632.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code632.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code632.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code632.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code632.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code632.extra 4))⟩]

private def edges632 : List (code632.Vertex × code632.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code632.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code632.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code632.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code632.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code632.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code632.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code632.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code632.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code632.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code632.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code632.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code632.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code632.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code632.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code632.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code632.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code632.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code632.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code632.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code632.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code632.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code632.extra 4))⟩, Sum.inl 3)]

private theorem increasing632 : MostafaCompact.increasing (vertices632.toList.map (vertexKey code632)) = true := Eq.refl true

private theorem verticesChecked632 : (letI := codeOrder code632; vertexVector code632.Vertex) = vertices632 :=
  vertexVector_of_increasing code632 vertices632 increasing632

private theorem edgesChecked632 : ((orderedEdges code632) == edges632) = true := Eq.refl true

private theorem adjRaw632 : ((predecessorsFrom code632 vertices632 edges632).toList == adj632.toList) = true := Eq.refl true

private theorem adjChecked632 : (letI := codeOrder code632; indexedPredecessors code632.graph) = adj632 := by
  rw [← predecessorsFrom_eq, verticesChecked632, beq_iff_eq.mp edgesChecked632]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw632)

private theorem serial632 : serialCode code632 = [16, 290, 307, 547, 819] := Eq.refl [16, 290, 307, 547, 819]

private theorem decoded632 : decodeKey 4 [16, 290, 307, 547, 819] = some code632 := by
  rw [← serial632]
  exact decodeKey_serial code632 (by decide) (by decide +kernel)

private def code633 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 3, 7].get⟩

private def adj633 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 7], [2, 8, 14], [3, 6], [5, 7], [3, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness633 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (5, 2), (6, 2), (4, 2), (7, 2), (8, 4), (7, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled633 : Vector Nat 15 := #v[0, 52, 224, 134, 214, 24, 2, 24, 88, 60, 32, 18, 32, 60, 88]

private theorem bfs633 : bfsCheck 15 (adjData adj633) (witnessData witness633) = true := Eq.refl true

private theorem scores633 : scoresCheck 15 4 (witnessData witness633) scaled633.toList = true := Eq.refl true

private theorem margin633 : marginCheck 15 (adjData adj633) scaled633.toList = true := Eq.refl true

private def vertices633 : Vector code633.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code633.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code633.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code633.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code633.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code633.extra 4))⟩]

private def edges633 : List (code633.Vertex × code633.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code633.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code633.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code633.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code633.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code633.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code633.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code633.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code633.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code633.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code633.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code633.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code633.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code633.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code633.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code633.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code633.extra 4))⟩, Sum.inl 3)]

private theorem increasing633 : MostafaCompact.increasing (vertices633.toList.map (vertexKey code633)) = true := Eq.refl true

private theorem verticesChecked633 : (letI := codeOrder code633; vertexVector code633.Vertex) = vertices633 :=
  vertexVector_of_increasing code633 vertices633 increasing633

private theorem edgesChecked633 : ((orderedEdges code633) == edges633) = true := Eq.refl true

private theorem adjRaw633 : ((predecessorsFrom code633 vertices633 edges633).toList == adj633.toList) = true := Eq.refl true

private theorem adjChecked633 : (letI := codeOrder code633; indexedPredecessors code633.graph) = adj633 := by
  rw [← predecessorsFrom_eq, verticesChecked633, beq_iff_eq.mp edgesChecked633]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw633)

private theorem serial633 : serialCode code633 = [17, 288, 304, 547, 823] := Eq.refl [17, 288, 304, 547, 823]

private theorem decoded633 : decodeKey 4 [17, 288, 304, 547, 823] = some code633 := by
  rw [← serial633]
  exact decodeKey_serial code633 (by decide) (by decide +kernel)

private def code634 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 4, 6].get⟩

private def adj634 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 9, 14], [3, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness634 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled634 : Vector Nat 15 := #v[0, 13, 59, 41, 51, 11, 1, 1, 11, 19, 11, 3, 3, 11, 19]

private theorem bfs634 : bfsCheck 15 (adjData adj634) (witnessData witness634) = true := Eq.refl true

private theorem scores634 : scoresCheck 15 1 (witnessData witness634) scaled634.toList = true := Eq.refl true

private theorem margin634 : marginCheck 15 (adjData adj634) scaled634.toList = true := Eq.refl true

private def vertices634 : Vector code634.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code634.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code634.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code634.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code634.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code634.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code634.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code634.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code634.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code634.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code634.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code634.extra 4))⟩]

private def edges634 : List (code634.Vertex × code634.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code634.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code634.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code634.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code634.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code634.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code634.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code634.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code634.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code634.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code634.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code634.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code634.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code634.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code634.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code634.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code634.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code634.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code634.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code634.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code634.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code634.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code634.extra 4))⟩, Sum.inl 3)]

private theorem increasing634 : MostafaCompact.increasing (vertices634.toList.map (vertexKey code634)) = true := Eq.refl true

private theorem verticesChecked634 : (letI := codeOrder code634; vertexVector code634.Vertex) = vertices634 :=
  vertexVector_of_increasing code634 vertices634 increasing634

private theorem edgesChecked634 : ((orderedEdges code634) == edges634) = true := Eq.refl true

private theorem adjRaw634 : ((predecessorsFrom code634 vertices634 edges634).toList == adj634.toList) = true := Eq.refl true

private theorem adjChecked634 : (letI := codeOrder code634; indexedPredecessors code634.graph) = adj634 := by
  rw [← predecessorsFrom_eq, verticesChecked634, beq_iff_eq.mp edgesChecked634]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw634)

private theorem serial634 : serialCode code634 = [17, 288, 304, 548, 822] := Eq.refl [17, 288, 304, 548, 822]

private theorem decoded634 : decodeKey 4 [17, 288, 304, 548, 822] = some code634 := by
  rw [← serial634]
  exact decodeKey_serial code634 (by decide) (by decide +kernel)

private def code635 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[1, 0, 0, 5, 5].get⟩

private def adj635 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 9], [2, 10, 14], [3, 6], [5, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness635 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (4, 2), (5, 2), (3, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled635 : Vector Nat 15 := #v[0, 52, 240, 188, 188, 62, 26, 8, 26, 62, 62, 26, 8, 26, 62]

private theorem bfs635 : bfsCheck 15 (adjData adj635) (witnessData witness635) = true := Eq.refl true

private theorem scores635 : scoresCheck 15 4 (witnessData witness635) scaled635.toList = true := Eq.refl true

private theorem margin635 : marginCheck 15 (adjData adj635) scaled635.toList = true := Eq.refl true

private def vertices635 : Vector code635.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code635.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code635.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code635.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code635.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code635.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code635.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code635.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code635.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code635.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code635.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code635.extra 4))⟩]

private def edges635 : List (code635.Vertex × code635.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code635.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code635.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code635.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code635.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code635.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code635.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code635.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code635.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code635.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code635.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code635.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code635.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code635.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code635.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code635.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code635.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code635.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code635.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code635.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code635.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code635.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code635.extra 4))⟩, Sum.inl 3)]

private theorem increasing635 : MostafaCompact.increasing (vertices635.toList.map (vertexKey code635)) = true := Eq.refl true

private theorem verticesChecked635 : (letI := codeOrder code635; vertexVector code635.Vertex) = vertices635 :=
  vertexVector_of_increasing code635 vertices635 increasing635

private theorem edgesChecked635 : ((orderedEdges code635) == edges635) = true := Eq.refl true

private theorem adjRaw635 : ((predecessorsFrom code635 vertices635 edges635).toList == adj635.toList) = true := Eq.refl true

private theorem adjChecked635 : (letI := codeOrder code635; indexedPredecessors code635.graph) = adj635 := by
  rw [← predecessorsFrom_eq, verticesChecked635, beq_iff_eq.mp edgesChecked635]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw635)

private theorem serial635 : serialCode code635 = [17, 288, 304, 549, 821] := Eq.refl [17, 288, 304, 549, 821]

private theorem decoded635 : decodeKey 4 [17, 288, 304, 549, 821] = some code635 := by
  rw [← serial635]
  exact decodeKey_serial code635 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 624).take 12 = [[16, 289, 305, 548, 821], [16, 289, 306, 547, 821], [16, 289, 306, 548, 820], [16, 289, 306, 549, 819], [16, 289, 307, 547, 820], [16, 289, 307, 548, 819], [16, 289, 308, 547, 819], [16, 290, 306, 547, 820], [16, 290, 307, 547, 819], [17, 288, 304, 547, 823], [17, 288, 304, 548, 822], [17, 288, 304, 549, 821]] :=
  Eq.refl [[16, 289, 305, 548, 821], [16, 289, 306, 547, 821], [16, 289, 306, 548, 820], [16, 289, 306, 549, 819], [16, 289, 307, 547, 820], [16, 289, 307, 548, 819], [16, 289, 308, 547, 819], [16, 290, 306, 547, 820], [16, 290, 307, 547, 819], [17, 288, 304, 547, 823], [17, 288, 304, 548, 822], [17, 288, 304, 549, 821]]

theorem slice624 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 624 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded624 (MostafaFinal.strict_of_compact code624 adj624 witness624
    scaled624 2 adjChecked624.symm bfs624 scores624 margin624)
  (scoresOn_cons decoded625 (MostafaFinal.strict_of_compact code625 adj625 witness625
    scaled625 4 adjChecked625.symm bfs625 scores625 margin625)
  (scoresOn_cons decoded626 (MostafaFinal.strict_of_compact code626 adj626 witness626
    scaled626 1 adjChecked626.symm bfs626 scores626 margin626)
  (scoresOn_cons decoded627 (MostafaFinal.strict_of_compact code627 adj627 witness627
    scaled627 4 adjChecked627.symm bfs627 scores627 margin627)
  (scoresOn_cons decoded628 (MostafaFinal.strict_of_compact code628 adj628 witness628
    scaled628 2 adjChecked628.symm bfs628 scores628 margin628)
  (scoresOn_cons decoded629 (MostafaFinal.strict_of_compact code629 adj629 witness629
    scaled629 2 adjChecked629.symm bfs629 scores629 margin629)
  (scoresOn_cons decoded630 (MostafaFinal.strict_of_compact code630 adj630 witness630
    scaled630 4 adjChecked630.symm bfs630 scores630 margin630)
  (scoresOn_cons decoded631 (MostafaFinal.strict_of_compact code631 adj631 witness631
    scaled631 2 adjChecked631.symm bfs631 scores631 margin631)
  (scoresOn_cons decoded632 (MostafaFinal.strict_of_compact code632 adj632 witness632
    scaled632 4 adjChecked632.symm bfs632 scores632 margin632)
  (scoresOn_cons decoded633 (MostafaFinal.strict_of_compact code633 adj633 witness633
    scaled633 4 adjChecked633.symm bfs633 scores633 margin633)
  (scoresOn_cons decoded634 (MostafaFinal.strict_of_compact code634 adj634 witness634
    scaled634 1 adjChecked634.symm bfs634 scores634 margin634)
  (scoresOn_cons decoded635 (MostafaFinal.strict_of_compact code635 adj635 witness635
    scaled635 4 adjChecked635.symm bfs635 scores635 margin635)
  (scoresOn_nil 4)))))))))))))

end Orbit4At624N12
