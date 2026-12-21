/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1548N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1548 through 1559. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1548N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1548 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 3, 7].get⟩

private def adj1548 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 8], [2, 7, 14], [3, 6], [5, 7], [4, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1548 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (5, 1), (6, 3), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (3, 1), (6, 3), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1548 : Vector Nat 15 := #v[0, 78, 214, 191, 191, 47, 28, 47, 123, 93, 65, 52, 65, 93, 123]

private theorem bfs1548 : bfsCheck 15 (adjData adj1548) (witnessData witness1548) = true := Eq.refl true

private theorem scores1548 : scoresCheck 15 6 (witnessData witness1548) scaled1548.toList = true := Eq.refl true

private theorem margin1548 : marginCheck 15 (adjData adj1548) scaled1548.toList = true := Eq.refl true

private def vertices1548 : Vector code1548.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1548.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1548.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1548.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1548.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1548.extra 4))⟩]

private def edges1548 : List (code1548.Vertex × code1548.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1548.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1548.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1548.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1548.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1548.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1548.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1548.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1548.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1548.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1548.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1548.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1548.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1548.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1548.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1548.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1548.extra 4))⟩, Sum.inl 3)]

private theorem increasing1548 : MostafaCompact.increasing (vertices1548.toList.map (vertexKey code1548)) = true := Eq.refl true

private theorem verticesChecked1548 : (letI := codeOrder code1548; vertexVector code1548.Vertex) = vertices1548 :=
  vertexVector_of_increasing code1548 vertices1548 increasing1548

private theorem edgesChecked1548 : ((orderedEdges code1548) == edges1548) = true := Eq.refl true

private theorem adjRaw1548 : ((predecessorsFrom code1548 vertices1548 edges1548).toList == adj1548.toList) = true := Eq.refl true

private theorem adjChecked1548 : (letI := codeOrder code1548; indexedPredecessors code1548.graph) = adj1548 := by
  rw [← predecessorsFrom_eq, verticesChecked1548, beq_iff_eq.mp edgesChecked1548]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1548)

private theorem serial1548 : serialCode code1548 = [17, 288, 304, 563, 567] := Eq.refl [17, 288, 304, 563, 567]

private theorem decoded1548 : decodeKey 4 [17, 288, 304, 563, 567] = some code1548 := by
  rw [← serial1548]
  exact decodeKey_serial code1548 (by decide) (by decide +kernel)

private def code1549 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 4, 6].get⟩

private def adj1549 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 9], [2, 8, 14], [3, 6], [5, 7], [6, 8], [4, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1549 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1549 : Vector Nat 15 := #v[0, 26, 72, 66, 66, 22, 11, 11, 22, 36, 24, 15, 15, 24, 36]

private theorem bfs1549 : bfsCheck 15 (adjData adj1549) (witnessData witness1549) = true := Eq.refl true

private theorem scores1549 : scoresCheck 15 2 (witnessData witness1549) scaled1549.toList = true := Eq.refl true

private theorem margin1549 : marginCheck 15 (adjData adj1549) scaled1549.toList = true := Eq.refl true

private def vertices1549 : Vector code1549.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1549.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1549.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1549.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1549.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1549.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1549.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1549.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1549.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1549.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1549.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1549.extra 4))⟩]

private def edges1549 : List (code1549.Vertex × code1549.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1549.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1549.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1549.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1549.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1549.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1549.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1549.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1549.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1549.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1549.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1549.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1549.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1549.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1549.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1549.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1549.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1549.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1549.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1549.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1549.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1549.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1549.extra 4))⟩, Sum.inl 3)]

private theorem increasing1549 : MostafaCompact.increasing (vertices1549.toList.map (vertexKey code1549)) = true := Eq.refl true

private theorem verticesChecked1549 : (letI := codeOrder code1549; vertexVector code1549.Vertex) = vertices1549 :=
  vertexVector_of_increasing code1549 vertices1549 increasing1549

private theorem edgesChecked1549 : ((orderedEdges code1549) == edges1549) = true := Eq.refl true

private theorem adjRaw1549 : ((predecessorsFrom code1549 vertices1549 edges1549).toList == adj1549.toList) = true := Eq.refl true

private theorem adjChecked1549 : (letI := codeOrder code1549; indexedPredecessors code1549.graph) = adj1549 := by
  rw [← predecessorsFrom_eq, verticesChecked1549, beq_iff_eq.mp edgesChecked1549]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1549)

private theorem serial1549 : serialCode code1549 = [17, 288, 304, 564, 566] := Eq.refl [17, 288, 304, 564, 566]

private theorem decoded1549 : decodeKey 4 [17, 288, 304, 564, 566] = some code1549 := by
  rw [← serial1549]
  exact decodeKey_serial code1549 (by decide) (by decide +kernel)

private def code1550 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 0, 5, 5].get⟩

private def adj1550 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 4], [2, 5, 10], [2, 9, 14], [3, 6], [5, 7], [6, 8], [7, 9], [4, 8], [3, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1550 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1550 : Vector Nat 15 := #v[0, 78, 220, 203, 203, 90, 53, 37, 53, 90, 90, 53, 37, 53, 90]

private theorem bfs1550 : bfsCheck 15 (adjData adj1550) (witnessData witness1550) = true := Eq.refl true

private theorem scores1550 : scoresCheck 15 6 (witnessData witness1550) scaled1550.toList = true := Eq.refl true

private theorem margin1550 : marginCheck 15 (adjData adj1550) scaled1550.toList = true := Eq.refl true

private def vertices1550 : Vector code1550.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1550.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1550.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1550.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1550.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1550.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1550.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1550.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1550.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1550.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1550.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1550.extra 4))⟩]

private def edges1550 : List (code1550.Vertex × code1550.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1550.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1550.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1550.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1550.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1550.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1550.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1550.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1550.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1550.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1550.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1550.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code1550.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1550.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1550.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1550.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1550.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1550.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1550.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1550.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1550.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1550.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1550.extra 4))⟩, Sum.inl 3)]

private theorem increasing1550 : MostafaCompact.increasing (vertices1550.toList.map (vertexKey code1550)) = true := Eq.refl true

private theorem verticesChecked1550 : (letI := codeOrder code1550; vertexVector code1550.Vertex) = vertices1550 :=
  vertexVector_of_increasing code1550 vertices1550 increasing1550

private theorem edgesChecked1550 : ((orderedEdges code1550) == edges1550) = true := Eq.refl true

private theorem adjRaw1550 : ((predecessorsFrom code1550 vertices1550 edges1550).toList == adj1550.toList) = true := Eq.refl true

private theorem adjChecked1550 : (letI := codeOrder code1550; indexedPredecessors code1550.graph) = adj1550 := by
  rw [← predecessorsFrom_eq, verticesChecked1550, beq_iff_eq.mp edgesChecked1550]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1550)

private theorem serial1550 : serialCode code1550 = [17, 288, 304, 565, 565] := Eq.refl [17, 288, 304, 565, 565]

private theorem decoded1550 : decodeKey 4 [17, 288, 304, 565, 565] = some code1550 := by
  rw [← serial1550]
  exact decodeKey_serial code1550 (by decide) (by decide +kernel)

private def code1551 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 0, 9].get⟩

private def adj1551 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 6], [3, 5, 14], [2, 4], [3, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1551 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (5, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (6, 2), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1551 : Vector Nat 15 := #v[0, 26, 53, 73, 59, 15, 50, 42, 34, 26, 20, 22, 30, 38, 46]

private theorem bfs1551 : bfsCheck 15 (adjData adj1551) (witnessData witness1551) = true := Eq.refl true

private theorem scores1551 : scoresCheck 15 2 (witnessData witness1551) scaled1551.toList = true := Eq.refl true

private theorem margin1551 : marginCheck 15 (adjData adj1551) scaled1551.toList = true := Eq.refl true

private def vertices1551 : Vector code1551.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1551.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1551.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1551.extra 4))⟩]

private def edges1551 : List (code1551.Vertex × code1551.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1551.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1551.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1551.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1551.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1551.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1551.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1551.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1551.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1551.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1551.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1551.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1551.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1551.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1551.extra 4))⟩, Sum.inl 3)]

private theorem increasing1551 : MostafaCompact.increasing (vertices1551.toList.map (vertexKey code1551)) = true := Eq.refl true

private theorem verticesChecked1551 : (letI := codeOrder code1551; vertexVector code1551.Vertex) = vertices1551 :=
  vertexVector_of_increasing code1551 vertices1551 increasing1551

private theorem edgesChecked1551 : ((orderedEdges code1551) == edges1551) = true := Eq.refl true

private theorem adjRaw1551 : ((predecessorsFrom code1551 vertices1551 edges1551).toList == adj1551.toList) = true := Eq.refl true

private theorem adjChecked1551 : (letI := codeOrder code1551; indexedPredecessors code1551.graph) = adj1551 := by
  rw [← predecessorsFrom_eq, verticesChecked1551, beq_iff_eq.mp edgesChecked1551]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1551)

private theorem serial1551 : serialCode code1551 = [17, 288, 305, 560, 569] := Eq.refl [17, 288, 305, 560, 569]

private theorem decoded1551 : decodeKey 4 [17, 288, 305, 560, 569] = some code1551 := by
  rw [← serial1551]
  exact decodeKey_serial code1551 (by decide) (by decide +kernel)

private def code1552 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 1, 8].get⟩

private def adj1552 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [5, 6, 14], [2, 4], [3, 4], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1552 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (6, 2), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1552 : Vector Nat 15 := #v[0, 26, 57, 60, 52, 27, 20, 46, 38, 30, 23, 21, 26, 34, 42]

private theorem bfs1552 : bfsCheck 15 (adjData adj1552) (witnessData witness1552) = true := Eq.refl true

private theorem scores1552 : scoresCheck 15 2 (witnessData witness1552) scaled1552.toList = true := Eq.refl true

private theorem margin1552 : marginCheck 15 (adjData adj1552) scaled1552.toList = true := Eq.refl true

private def vertices1552 : Vector code1552.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1552.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1552.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1552.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1552.extra 4))⟩]

private def edges1552 : List (code1552.Vertex × code1552.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1552.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1552.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1552.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1552.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1552.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1552.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1552.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1552.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1552.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1552.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1552.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1552.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1552.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1552.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1552.extra 4))⟩, Sum.inl 3)]

private theorem increasing1552 : MostafaCompact.increasing (vertices1552.toList.map (vertexKey code1552)) = true := Eq.refl true

private theorem verticesChecked1552 : (letI := codeOrder code1552; vertexVector code1552.Vertex) = vertices1552 :=
  vertexVector_of_increasing code1552 vertices1552 increasing1552

private theorem edgesChecked1552 : ((orderedEdges code1552) == edges1552) = true := Eq.refl true

private theorem adjRaw1552 : ((predecessorsFrom code1552 vertices1552 edges1552).toList == adj1552.toList) = true := Eq.refl true

private theorem adjChecked1552 : (letI := codeOrder code1552; indexedPredecessors code1552.graph) = adj1552 := by
  rw [← predecessorsFrom_eq, verticesChecked1552, beq_iff_eq.mp edgesChecked1552]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1552)

private theorem serial1552 : serialCode code1552 = [17, 288, 305, 561, 568] := Eq.refl [17, 288, 305, 561, 568]

private theorem decoded1552 : decodeKey 4 [17, 288, 305, 561, 568] = some code1552 := by
  rw [← serial1552]
  exact decodeKey_serial code1552 (by decide) (by decide +kernel)

private def code1553 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 2, 7].get⟩

private def adj1553 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 8], [5, 7, 14], [2, 4], [3, 7], [4, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1553 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1553 : Vector Nat 15 := #v[0, 26, 63, 60, 52, 33, 17, 15, 42, 34, 26, 20, 22, 30, 38]

private theorem bfs1553 : bfsCheck 15 (adjData adj1553) (witnessData witness1553) = true := Eq.refl true

private theorem scores1553 : scoresCheck 15 2 (witnessData witness1553) scaled1553.toList = true := Eq.refl true

private theorem margin1553 : marginCheck 15 (adjData adj1553) scaled1553.toList = true := Eq.refl true

private def vertices1553 : Vector code1553.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1553.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1553.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1553.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1553.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1553.extra 4))⟩]

private def edges1553 : List (code1553.Vertex × code1553.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1553.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1553.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1553.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1553.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1553.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1553.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1553.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1553.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1553.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1553.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1553.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1553.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1553.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1553.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1553.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1553.extra 4))⟩, Sum.inl 3)]

private theorem increasing1553 : MostafaCompact.increasing (vertices1553.toList.map (vertexKey code1553)) = true := Eq.refl true

private theorem verticesChecked1553 : (letI := codeOrder code1553; vertexVector code1553.Vertex) = vertices1553 :=
  vertexVector_of_increasing code1553 vertices1553 increasing1553

private theorem edgesChecked1553 : ((orderedEdges code1553) == edges1553) = true := Eq.refl true

private theorem adjRaw1553 : ((predecessorsFrom code1553 vertices1553 edges1553).toList == adj1553.toList) = true := Eq.refl true

private theorem adjChecked1553 : (letI := codeOrder code1553; indexedPredecessors code1553.graph) = adj1553 := by
  rw [← predecessorsFrom_eq, verticesChecked1553, beq_iff_eq.mp edgesChecked1553]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1553)

private theorem serial1553 : serialCode code1553 = [17, 288, 305, 562, 567] := Eq.refl [17, 288, 305, 562, 567]

private theorem decoded1553 : decodeKey 4 [17, 288, 305, 562, 567] = some code1553 := by
  rw [← serial1553]
  exact decodeKey_serial code1553 (by decide) (by decide +kernel)

private def code1554 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 3, 6].get⟩

private def adj1554 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 9], [5, 8, 14], [2, 4], [3, 7], [6, 8], [4, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1554 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 2), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1554 : Vector Nat 15 := #v[0, 26, 66, 62, 54, 36, 20, 14, 16, 38, 28, 20, 18, 24, 34]

private theorem bfs1554 : bfsCheck 15 (adjData adj1554) (witnessData witness1554) = true := Eq.refl true

private theorem scores1554 : scoresCheck 15 2 (witnessData witness1554) scaled1554.toList = true := Eq.refl true

private theorem margin1554 : marginCheck 15 (adjData adj1554) scaled1554.toList = true := Eq.refl true

private def vertices1554 : Vector code1554.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1554.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1554.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1554.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1554.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1554.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1554.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1554.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1554.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1554.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1554.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1554.extra 4))⟩]

private def edges1554 : List (code1554.Vertex × code1554.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1554.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1554.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1554.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1554.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1554.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1554.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1554.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1554.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1554.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1554.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1554.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1554.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1554.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1554.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1554.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1554.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1554.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1554.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1554.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1554.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1554.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1554.extra 4))⟩, Sum.inl 3)]

private theorem increasing1554 : MostafaCompact.increasing (vertices1554.toList.map (vertexKey code1554)) = true := Eq.refl true

private theorem verticesChecked1554 : (letI := codeOrder code1554; vertexVector code1554.Vertex) = vertices1554 :=
  vertexVector_of_increasing code1554 vertices1554 increasing1554

private theorem edgesChecked1554 : ((orderedEdges code1554) == edges1554) = true := Eq.refl true

private theorem adjRaw1554 : ((predecessorsFrom code1554 vertices1554 edges1554).toList == adj1554.toList) = true := Eq.refl true

private theorem adjChecked1554 : (letI := codeOrder code1554; indexedPredecessors code1554.graph) = adj1554 := by
  rw [← predecessorsFrom_eq, verticesChecked1554, beq_iff_eq.mp edgesChecked1554]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1554)

private theorem serial1554 : serialCode code1554 = [17, 288, 305, 563, 566] := Eq.refl [17, 288, 305, 563, 566]

private theorem decoded1554 : decodeKey 4 [17, 288, 305, 563, 566] = some code1554 := by
  rw [← serial1554]
  exact decodeKey_serial code1554 (by decide) (by decide +kernel)

private def code1555 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 1, 4, 5].get⟩

private def adj1555 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 10], [5, 9, 14], [2, 4], [3, 7], [6, 8], [7, 9], [4, 8], [3, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1555 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1555 : Vector Nat 15 := #v[0, 26, 67, 64, 56, 37, 26, 17, 15, 22, 32, 22, 16, 18, 28]

private theorem bfs1555 : bfsCheck 15 (adjData adj1555) (witnessData witness1555) = true := Eq.refl true

private theorem scores1555 : scoresCheck 15 2 (witnessData witness1555) scaled1555.toList = true := Eq.refl true

private theorem margin1555 : marginCheck 15 (adjData adj1555) scaled1555.toList = true := Eq.refl true

private def vertices1555 : Vector code1555.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1555.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1555.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1555.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1555.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1555.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1555.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1555.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1555.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1555.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1555.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1555.extra 4))⟩]

private def edges1555 : List (code1555.Vertex × code1555.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1555.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1555.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1555.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1555.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1555.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1555.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1555.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1555.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1555.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1555.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1555.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1555.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1555.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1555.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1555.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1555.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1555.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1555.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1555.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1555.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1555.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1555.extra 4))⟩, Sum.inl 3)]

private theorem increasing1555 : MostafaCompact.increasing (vertices1555.toList.map (vertexKey code1555)) = true := Eq.refl true

private theorem verticesChecked1555 : (letI := codeOrder code1555; vertexVector code1555.Vertex) = vertices1555 :=
  vertexVector_of_increasing code1555 vertices1555 increasing1555

private theorem edgesChecked1555 : ((orderedEdges code1555) == edges1555) = true := Eq.refl true

private theorem adjRaw1555 : ((predecessorsFrom code1555 vertices1555 edges1555).toList == adj1555.toList) = true := Eq.refl true

private theorem adjChecked1555 : (letI := codeOrder code1555; indexedPredecessors code1555.graph) = adj1555 := by
  rw [← predecessorsFrom_eq, verticesChecked1555, beq_iff_eq.mp edgesChecked1555]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1555)

private theorem serial1555 : serialCode code1555 = [17, 288, 305, 564, 565] := Eq.refl [17, 288, 305, 564, 565]

private theorem decoded1555 : decodeKey 4 [17, 288, 305, 564, 565] = some code1555 := by
  rw [← serial1555]
  exact decodeKey_serial code1555 (by decide) (by decide +kernel)

private def code1556 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 0, 8].get⟩

private def adj1556 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 7], [3, 6, 14], [2, 6], [4, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1556 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (5, 2), (6, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (4, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1556 : Vector Nat 15 := #v[0, 26, 58, 85, 63, 6, 10, 48, 38, 28, 19, 17, 24, 34, 44]

private theorem bfs1556 : bfsCheck 15 (adjData adj1556) (witnessData witness1556) = true := Eq.refl true

private theorem scores1556 : scoresCheck 15 2 (witnessData witness1556) scaled1556.toList = true := Eq.refl true

private theorem margin1556 : marginCheck 15 (adjData adj1556) scaled1556.toList = true := Eq.refl true

private def vertices1556 : Vector code1556.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1556.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1556.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1556.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1556.extra 4))⟩]

private def edges1556 : List (code1556.Vertex × code1556.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1556.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1556.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1556.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1556.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1556.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1556.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1556.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1556.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1556.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1556.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1556.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1556.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1556.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1556.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1556.extra 4))⟩, Sum.inl 3)]

private theorem increasing1556 : MostafaCompact.increasing (vertices1556.toList.map (vertexKey code1556)) = true := Eq.refl true

private theorem verticesChecked1556 : (letI := codeOrder code1556; vertexVector code1556.Vertex) = vertices1556 :=
  vertexVector_of_increasing code1556 vertices1556 increasing1556

private theorem edgesChecked1556 : ((orderedEdges code1556) == edges1556) = true := Eq.refl true

private theorem adjRaw1556 : ((predecessorsFrom code1556 vertices1556 edges1556).toList == adj1556.toList) = true := Eq.refl true

private theorem adjChecked1556 : (letI := codeOrder code1556; indexedPredecessors code1556.graph) = adj1556 := by
  rw [← predecessorsFrom_eq, verticesChecked1556, beq_iff_eq.mp edgesChecked1556]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1556)

private theorem serial1556 : serialCode code1556 = [17, 288, 306, 560, 568] := Eq.refl [17, 288, 306, 560, 568]

private theorem decoded1556 : decodeKey 4 [17, 288, 306, 560, 568] = some code1556 := by
  rw [← serial1556]
  exact decodeKey_serial code1556 (by decide) (by decide +kernel)

private def code1557 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 1, 7].get⟩

private def adj1557 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 8], [6, 7, 14], [2, 6], [4, 5], [3, 4], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1557 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 3), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (4, 1), (6, 2), (5, 1), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 3), (7, 3), (6, 3), (5, 2), (3, 1), (5, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1557 : Vector Nat 15 := #v[0, 78, 185, 217, 163, 62, 63, 92, 133, 103, 75, 56, 59, 83, 113]

private theorem bfs1557 : bfsCheck 15 (adjData adj1557) (witnessData witness1557) = true := Eq.refl true

private theorem scores1557 : scoresCheck 15 6 (witnessData witness1557) scaled1557.toList = true := Eq.refl true

private theorem margin1557 : marginCheck 15 (adjData adj1557) scaled1557.toList = true := Eq.refl true

private def vertices1557 : Vector code1557.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1557.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1557.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1557.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1557.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1557.extra 4))⟩]

private def edges1557 : List (code1557.Vertex × code1557.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1557.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1557.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1557.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1557.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1557.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1557.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1557.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1557.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1557.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1557.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1557.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1557.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1557.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1557.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1557.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1557.extra 4))⟩, Sum.inl 3)]

private theorem increasing1557 : MostafaCompact.increasing (vertices1557.toList.map (vertexKey code1557)) = true := Eq.refl true

private theorem verticesChecked1557 : (letI := codeOrder code1557; vertexVector code1557.Vertex) = vertices1557 :=
  vertexVector_of_increasing code1557 vertices1557 increasing1557

private theorem edgesChecked1557 : ((orderedEdges code1557) == edges1557) = true := Eq.refl true

private theorem adjRaw1557 : ((predecessorsFrom code1557 vertices1557 edges1557).toList == adj1557.toList) = true := Eq.refl true

private theorem adjChecked1557 : (letI := codeOrder code1557; indexedPredecessors code1557.graph) = adj1557 := by
  rw [← predecessorsFrom_eq, verticesChecked1557, beq_iff_eq.mp edgesChecked1557]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1557)

private theorem serial1557 : serialCode code1557 = [17, 288, 306, 561, 567] := Eq.refl [17, 288, 306, 561, 567]

private theorem decoded1557 : decodeKey 4 [17, 288, 306, 561, 567] = some code1557 := by
  rw [← serial1557]
  exact decodeKey_serial code1557 (by decide) (by decide +kernel)

private def code1558 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 2, 6].get⟩

private def adj1558 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 9], [6, 8, 14], [2, 6], [4, 5], [3, 8], [4, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1558 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1558 : Vector Nat 15 := #v[0, 26, 64, 64, 48, 30, 28, 22, 18, 40, 30, 22, 18, 22, 32]

private theorem bfs1558 : bfsCheck 15 (adjData adj1558) (witnessData witness1558) = true := Eq.refl true

private theorem scores1558 : scoresCheck 15 2 (witnessData witness1558) scaled1558.toList = true := Eq.refl true

private theorem margin1558 : marginCheck 15 (adjData adj1558) scaled1558.toList = true := Eq.refl true

private def vertices1558 : Vector code1558.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1558.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1558.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1558.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1558.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1558.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1558.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1558.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1558.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1558.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1558.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1558.extra 4))⟩]

private def edges1558 : List (code1558.Vertex × code1558.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1558.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1558.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1558.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1558.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1558.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1558.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1558.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1558.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1558.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1558.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1558.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1558.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1558.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1558.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1558.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1558.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1558.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1558.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1558.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1558.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1558.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1558.extra 4))⟩, Sum.inl 3)]

private theorem increasing1558 : MostafaCompact.increasing (vertices1558.toList.map (vertexKey code1558)) = true := Eq.refl true

private theorem verticesChecked1558 : (letI := codeOrder code1558; vertexVector code1558.Vertex) = vertices1558 :=
  vertexVector_of_increasing code1558 vertices1558 increasing1558

private theorem edgesChecked1558 : ((orderedEdges code1558) == edges1558) = true := Eq.refl true

private theorem adjRaw1558 : ((predecessorsFrom code1558 vertices1558 edges1558).toList == adj1558.toList) = true := Eq.refl true

private theorem adjChecked1558 : (letI := codeOrder code1558; indexedPredecessors code1558.graph) = adj1558 := by
  rw [← predecessorsFrom_eq, verticesChecked1558, beq_iff_eq.mp edgesChecked1558]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1558)

private theorem serial1558 : serialCode code1558 = [17, 288, 306, 562, 566] := Eq.refl [17, 288, 306, 562, 566]

private theorem decoded1558 : decodeKey 4 [17, 288, 306, 562, 566] = some code1558 := by
  rw [← serial1558]
  exact decodeKey_serial code1558 (by decide) (by decide +kernel)

private def code1559 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 0, 2, 3, 5].get⟩

private def adj1559 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 7, 10], [6, 9, 14], [2, 6], [4, 5], [3, 8], [7, 9], [4, 8], [3, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1559 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 3), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 3), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1559 : Vector Nat 15 := #v[0, 78, 199, 193, 145, 97, 91, 73, 55, 55, 104, 76, 58, 58, 80]

private theorem bfs1559 : bfsCheck 15 (adjData adj1559) (witnessData witness1559) = true := Eq.refl true

private theorem scores1559 : scoresCheck 15 6 (witnessData witness1559) scaled1559.toList = true := Eq.refl true

private theorem margin1559 : marginCheck 15 (adjData adj1559) scaled1559.toList = true := Eq.refl true

private def vertices1559 : Vector code1559.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1559.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1559.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1559.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1559.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1559.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1559.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1559.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1559.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1559.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1559.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1559.extra 4))⟩]

private def edges1559 : List (code1559.Vertex × code1559.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1559.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1559.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1559.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1559.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1559.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1559.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1559.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1559.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1559.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1559.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1559.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1559.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1559.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1559.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1559.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1559.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1559.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1559.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1559.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1559.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1559.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1559.extra 4))⟩, Sum.inl 3)]

private theorem increasing1559 : MostafaCompact.increasing (vertices1559.toList.map (vertexKey code1559)) = true := Eq.refl true

private theorem verticesChecked1559 : (letI := codeOrder code1559; vertexVector code1559.Vertex) = vertices1559 :=
  vertexVector_of_increasing code1559 vertices1559 increasing1559

private theorem edgesChecked1559 : ((orderedEdges code1559) == edges1559) = true := Eq.refl true

private theorem adjRaw1559 : ((predecessorsFrom code1559 vertices1559 edges1559).toList == adj1559.toList) = true := Eq.refl true

private theorem adjChecked1559 : (letI := codeOrder code1559; indexedPredecessors code1559.graph) = adj1559 := by
  rw [← predecessorsFrom_eq, verticesChecked1559, beq_iff_eq.mp edgesChecked1559]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1559)

private theorem serial1559 : serialCode code1559 = [17, 288, 306, 563, 565] := Eq.refl [17, 288, 306, 563, 565]

private theorem decoded1559 : decodeKey 4 [17, 288, 306, 563, 565] = some code1559 := by
  rw [← serial1559]
  exact decodeKey_serial code1559 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1548).take 12 = [[17, 288, 304, 563, 567], [17, 288, 304, 564, 566], [17, 288, 304, 565, 565], [17, 288, 305, 560, 569], [17, 288, 305, 561, 568], [17, 288, 305, 562, 567], [17, 288, 305, 563, 566], [17, 288, 305, 564, 565], [17, 288, 306, 560, 568], [17, 288, 306, 561, 567], [17, 288, 306, 562, 566], [17, 288, 306, 563, 565]] :=
  Eq.refl [[17, 288, 304, 563, 567], [17, 288, 304, 564, 566], [17, 288, 304, 565, 565], [17, 288, 305, 560, 569], [17, 288, 305, 561, 568], [17, 288, 305, 562, 567], [17, 288, 305, 563, 566], [17, 288, 305, 564, 565], [17, 288, 306, 560, 568], [17, 288, 306, 561, 567], [17, 288, 306, 562, 566], [17, 288, 306, 563, 565]]

theorem slice1548 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1548 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1548 (MostafaFinal.strict_of_compact code1548 adj1548 witness1548
    scaled1548 6 adjChecked1548.symm bfs1548 scores1548 margin1548)
  (scoresOn_cons decoded1549 (MostafaFinal.strict_of_compact code1549 adj1549 witness1549
    scaled1549 2 adjChecked1549.symm bfs1549 scores1549 margin1549)
  (scoresOn_cons decoded1550 (MostafaFinal.strict_of_compact code1550 adj1550 witness1550
    scaled1550 6 adjChecked1550.symm bfs1550 scores1550 margin1550)
  (scoresOn_cons decoded1551 (MostafaFinal.strict_of_compact code1551 adj1551 witness1551
    scaled1551 2 adjChecked1551.symm bfs1551 scores1551 margin1551)
  (scoresOn_cons decoded1552 (MostafaFinal.strict_of_compact code1552 adj1552 witness1552
    scaled1552 2 adjChecked1552.symm bfs1552 scores1552 margin1552)
  (scoresOn_cons decoded1553 (MostafaFinal.strict_of_compact code1553 adj1553 witness1553
    scaled1553 2 adjChecked1553.symm bfs1553 scores1553 margin1553)
  (scoresOn_cons decoded1554 (MostafaFinal.strict_of_compact code1554 adj1554 witness1554
    scaled1554 2 adjChecked1554.symm bfs1554 scores1554 margin1554)
  (scoresOn_cons decoded1555 (MostafaFinal.strict_of_compact code1555 adj1555 witness1555
    scaled1555 2 adjChecked1555.symm bfs1555 scores1555 margin1555)
  (scoresOn_cons decoded1556 (MostafaFinal.strict_of_compact code1556 adj1556 witness1556
    scaled1556 2 adjChecked1556.symm bfs1556 scores1556 margin1556)
  (scoresOn_cons decoded1557 (MostafaFinal.strict_of_compact code1557 adj1557 witness1557
    scaled1557 6 adjChecked1557.symm bfs1557 scores1557 margin1557)
  (scoresOn_cons decoded1558 (MostafaFinal.strict_of_compact code1558 adj1558 witness1558
    scaled1558 2 adjChecked1558.symm bfs1558 scores1558 margin1558)
  (scoresOn_cons decoded1559 (MostafaFinal.strict_of_compact code1559 adj1559 witness1559
    scaled1559 6 adjChecked1559.symm bfs1559 scores1559 margin1559)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1548N12
