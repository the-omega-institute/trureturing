/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1476N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1476 through 1487. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1476N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1476 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 1, 4].get⟩

private def adj1476 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 13, 14], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 14], [2, 11], [10, 12], [11, 13], [3, 12], [3, 9]]

private def witness1476 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (6, 2), (6, 1), (5, 1), (4, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1476 : Vector Nat 15 := #v[0, 62, 70, 60, 35, 26, 21, 22, 37, 28, 24, 14, 12, 20, 37]

private theorem bfs1476 : bfsCheck 15 (adjData adj1476) (witnessData witness1476) = true := Eq.refl true

private theorem scores1476 : scoresCheck 15 2 (witnessData witness1476) scaled1476.toList = true := Eq.refl true

private theorem margin1476 : marginCheck 15 (adjData adj1476) scaled1476.toList = true := Eq.refl true

private def vertices1476 : Vector code1476.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1476.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1476.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1476.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1476.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1476.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1476.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1476.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1476.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1476.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1476.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1476.extra 2))⟩]

private def edges1476 : List (code1476.Vertex × code1476.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1476.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1476.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1476.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1476.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1476.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1476.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1476.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1476.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1476.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1476.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1476.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1476.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1476.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1476.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1476.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1476.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1476.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1476.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1476.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1476.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1476.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1476.extra 4))⟩, Sum.inl 3)]

private theorem increasing1476 : MostafaCompact.increasing (vertices1476.toList.map (vertexKey code1476)) = true := Eq.refl true

private theorem verticesChecked1476 : (letI := codeOrder code1476; vertexVector code1476.Vertex) = vertices1476 :=
  vertexVector_of_increasing code1476 vertices1476 increasing1476

private theorem edgesChecked1476 : ((orderedEdges code1476) == edges1476) = true := Eq.refl true

private theorem adjRaw1476 : ((predecessorsFrom code1476 vertices1476 edges1476).toList == adj1476.toList) = true := Eq.refl true

private theorem adjChecked1476 : (letI := codeOrder code1476; indexedPredecessors code1476.graph) = adj1476 := by
  rw [← predecessorsFrom_eq, verticesChecked1476, beq_iff_eq.mp edgesChecked1476]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1476)

private theorem serial1476 : serialCode code1476 = [16, 288, 310, 561, 564] := Eq.refl [16, 288, 310, 561, 564]

private theorem decoded1476 : decodeKey 4 [16, 288, 310, 561, 564] = some code1476 := by
  rw [← serial1476]
  exact decodeKey_serial code1476 (by decide) (by decide +kernel)

private def code1477 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 2, 3].get⟩

private def adj1477 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 11], [9, 13, 14], [1, 5], [4, 6], [5, 7], [6, 10], [2, 9], [3, 8], [7, 14], [2, 12], [11, 13], [3, 12], [3, 10]]

private def witness1477 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (5, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (4, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (5, 1), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (2, 1), (3, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1477 : Vector Nat 15 := #v[0, 61, 61, 49, 37, 30, 26, 26, 28, 26, 29, 22, 18, 18, 35]

private theorem bfs1477 : bfsCheck 15 (adjData adj1477) (witnessData witness1477) = true := Eq.refl true

private theorem scores1477 : scoresCheck 15 2 (witnessData witness1477) scaled1477.toList = true := Eq.refl true

private theorem margin1477 : marginCheck 15 (adjData adj1477) scaled1477.toList = true := Eq.refl true

private def vertices1477 : Vector code1477.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1477.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1477.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1477.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1477.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1477.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1477.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1477.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1477.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1477.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1477.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1477.extra 2))⟩]

private def edges1477 : List (code1477.Vertex × code1477.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1477.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1477.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1477.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1477.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1477.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1477.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1477.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1477.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1477.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1477.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1477.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1477.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1477.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1477.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1477.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1477.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1477.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1477.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1477.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1477.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1477.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1477.extra 4))⟩, Sum.inl 3)]

private theorem increasing1477 : MostafaCompact.increasing (vertices1477.toList.map (vertexKey code1477)) = true := Eq.refl true

private theorem verticesChecked1477 : (letI := codeOrder code1477; vertexVector code1477.Vertex) = vertices1477 :=
  vertexVector_of_increasing code1477 vertices1477 increasing1477

private theorem edgesChecked1477 : ((orderedEdges code1477) == edges1477) = true := Eq.refl true

private theorem adjRaw1477 : ((predecessorsFrom code1477 vertices1477 edges1477).toList == adj1477.toList) = true := Eq.refl true

private theorem adjChecked1477 : (letI := codeOrder code1477; indexedPredecessors code1477.graph) = adj1477 := by
  rw [← predecessorsFrom_eq, verticesChecked1477, beq_iff_eq.mp edgesChecked1477]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1477)

private theorem serial1477 : serialCode code1477 = [16, 288, 310, 562, 563] := Eq.refl [16, 288, 310, 562, 563]

private theorem decoded1477 : decodeKey 4 [16, 288, 310, 562, 563] = some code1477 := by
  rw [← serial1477]
  exact decodeKey_serial code1477 (by decide) (by decide +kernel)

private def code1478 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 7, 0, 4].get⟩

private def adj1478 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 12, 14], [1, 5], [4, 6], [5, 7], [6, 8], [7, 13], [2, 10], [9, 11], [10, 12], [3, 11], [8, 14], [3, 13]]

private def witness1478 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 3), (6, 2), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 2), (7, 3), (6, 1), (5, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (5, 2), (6, 2), (7, 3), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1478 : Vector Nat 15 := #v[0, 198, 233, 212, 117, 87, 62, 56, 72, 69, 26, 23, 63, 99, 129]

private theorem bfs1478 : bfsCheck 15 (adjData adj1478) (witnessData witness1478) = true := Eq.refl true

private theorem scores1478 : scoresCheck 15 6 (witnessData witness1478) scaled1478.toList = true := Eq.refl true

private theorem margin1478 : marginCheck 15 (adjData adj1478) scaled1478.toList = true := Eq.refl true

private def vertices1478 : Vector code1478.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1478.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1478.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1478.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1478.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1478.extra 2))⟩]

private def edges1478 : List (code1478.Vertex × code1478.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1478.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1478.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1478.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1478.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1478.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1478.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1478.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1478.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1478.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1478.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1478.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1478.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1478.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1478.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1478.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1478.extra 4))⟩, Sum.inl 3)]

private theorem increasing1478 : MostafaCompact.increasing (vertices1478.toList.map (vertexKey code1478)) = true := Eq.refl true

private theorem verticesChecked1478 : (letI := codeOrder code1478; vertexVector code1478.Vertex) = vertices1478 :=
  vertexVector_of_increasing code1478 vertices1478 increasing1478

private theorem edgesChecked1478 : ((orderedEdges code1478) == edges1478) = true := Eq.refl true

private theorem adjRaw1478 : ((predecessorsFrom code1478 vertices1478 edges1478).toList == adj1478.toList) = true := Eq.refl true

private theorem adjChecked1478 : (letI := codeOrder code1478; indexedPredecessors code1478.graph) = adj1478 := by
  rw [← predecessorsFrom_eq, verticesChecked1478, beq_iff_eq.mp edgesChecked1478]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1478)

private theorem serial1478 : serialCode code1478 = [16, 288, 311, 560, 564] := Eq.refl [16, 288, 311, 560, 564]

private theorem decoded1478 : decodeKey 4 [16, 288, 311, 560, 564] = some code1478 := by
  rw [← serial1478]
  exact decodeKey_serial code1478 (by decide) (by decide +kernel)

private def code1479 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 7, 1, 3].get⟩

private def adj1479 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 12, 14], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 13], [2, 11], [10, 12], [3, 11], [9, 14], [3, 13]]

private def witness1479 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (2, 1), (6, 2), (0, 1), (1, 1), (2, 1), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (3, 2), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (5, 2), (6, 2), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1479 : Vector Nat 15 := #v[0, 64, 65, 56, 40, 32, 26, 24, 35, 26, 18, 11, 15, 32, 40]

private theorem bfs1479 : bfsCheck 15 (adjData adj1479) (witnessData witness1479) = true := Eq.refl true

private theorem scores1479 : scoresCheck 15 2 (witnessData witness1479) scaled1479.toList = true := Eq.refl true

private theorem margin1479 : marginCheck 15 (adjData adj1479) scaled1479.toList = true := Eq.refl true

private def vertices1479 : Vector code1479.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1479.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1479.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1479.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1479.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1479.extra 2))⟩]

private def edges1479 : List (code1479.Vertex × code1479.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1479.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1479.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1479.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1479.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1479.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1479.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1479.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1479.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1479.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1479.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1479.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1479.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1479.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1479.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1479.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1479.extra 4))⟩, Sum.inl 3)]

private theorem increasing1479 : MostafaCompact.increasing (vertices1479.toList.map (vertexKey code1479)) = true := Eq.refl true

private theorem verticesChecked1479 : (letI := codeOrder code1479; vertexVector code1479.Vertex) = vertices1479 :=
  vertexVector_of_increasing code1479 vertices1479 increasing1479

private theorem edgesChecked1479 : ((orderedEdges code1479) == edges1479) = true := Eq.refl true

private theorem adjRaw1479 : ((predecessorsFrom code1479 vertices1479 edges1479).toList == adj1479.toList) = true := Eq.refl true

private theorem adjChecked1479 : (letI := codeOrder code1479; indexedPredecessors code1479.graph) = adj1479 := by
  rw [← predecessorsFrom_eq, verticesChecked1479, beq_iff_eq.mp edgesChecked1479]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1479)

private theorem serial1479 : serialCode code1479 = [16, 288, 311, 561, 563] := Eq.refl [16, 288, 311, 561, 563]

private theorem decoded1479 : decodeKey 4 [16, 288, 311, 561, 563] = some code1479 := by
  rw [← serial1479]
  exact decodeKey_serial code1479 (by decide) (by decide +kernel)

private def code1480 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 7, 2, 2].get⟩

private def adj1480 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 11], [9, 12, 14], [1, 5], [4, 6], [5, 7], [6, 10], [2, 9], [3, 8], [7, 13], [2, 12], [3, 11], [10, 14], [3, 13]]

private def witness1480 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (6, 1), (3, 1), (4, 1), (7, 3), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (5, 1), (2, 1), (3, 1), (6, 3), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 1), (6, 3), (1, 1), (2, 1), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (3, 2), (0, 1), (5, 2), (6, 3), (5, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(3, 1), (2, 1), (3, 1), (6, 3), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 2), (2, 1), (5, 1), (6, 2), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 2), (5, 1), (1, 1), (6, 2), (5, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (0, 1), (1, 1), (5, 1), (2, 1), (3, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 3), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (4, 1), (0, 1), (5, 1), (4, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (2, 1), (3, 2), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 2), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 3), (6, 3), (5, 2), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (6, 3), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1480 : Vector Nat 15 := #v[0, 190, 178, 148, 124, 104, 88, 82, 70, 64, 86, 70, 64, 98, 116]

private theorem bfs1480 : bfsCheck 15 (adjData adj1480) (witnessData witness1480) = true := Eq.refl true

private theorem scores1480 : scoresCheck 15 6 (witnessData witness1480) scaled1480.toList = true := Eq.refl true

private theorem margin1480 : marginCheck 15 (adjData adj1480) scaled1480.toList = true := Eq.refl true

private def vertices1480 : Vector code1480.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1480.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1480.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1480.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1480.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1480.extra 2))⟩]

private def edges1480 : List (code1480.Vertex × code1480.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1480.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1480.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1480.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1480.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1480.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1480.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1480.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1480.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1480.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1480.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1480.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1480.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1480.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1480.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1480.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1480.extra 4))⟩, Sum.inl 3)]

private theorem increasing1480 : MostafaCompact.increasing (vertices1480.toList.map (vertexKey code1480)) = true := Eq.refl true

private theorem verticesChecked1480 : (letI := codeOrder code1480; vertexVector code1480.Vertex) = vertices1480 :=
  vertexVector_of_increasing code1480 vertices1480 increasing1480

private theorem edgesChecked1480 : ((orderedEdges code1480) == edges1480) = true := Eq.refl true

private theorem adjRaw1480 : ((predecessorsFrom code1480 vertices1480 edges1480).toList == adj1480.toList) = true := Eq.refl true

private theorem adjChecked1480 : (letI := codeOrder code1480; indexedPredecessors code1480.graph) = adj1480 := by
  rw [← predecessorsFrom_eq, verticesChecked1480, beq_iff_eq.mp edgesChecked1480]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1480)

private theorem serial1480 : serialCode code1480 = [16, 288, 311, 562, 562] := Eq.refl [16, 288, 311, 562, 562]

private theorem decoded1480 : decodeKey 4 [16, 288, 311, 562, 562] = some code1480 := by
  rw [← serial1480]
  exact decodeKey_serial code1480 (by decide) (by decide +kernel)

private def code1481 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 8, 0, 3].get⟩

private def adj1481 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 11, 14], [1, 5], [4, 6], [5, 7], [6, 8], [7, 12], [2, 10], [9, 11], [3, 10], [8, 13], [12, 14], [3, 13]]

private def witness1481 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (3, 1), (4, 1), (4, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 2), (6, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (0, 1), (1, 1), (2, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1481 : Vector Nat 15 := #v[0, 67, 71, 65, 43, 35, 27, 22, 23, 13, 2, 11, 29, 37, 45]

private theorem bfs1481 : bfsCheck 15 (adjData adj1481) (witnessData witness1481) = true := Eq.refl true

private theorem scores1481 : scoresCheck 15 2 (witnessData witness1481) scaled1481.toList = true := Eq.refl true

private theorem margin1481 : marginCheck 15 (adjData adj1481) scaled1481.toList = true := Eq.refl true

private def vertices1481 : Vector code1481.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1481.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1481.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1481.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1481.extra 2))⟩]

private def edges1481 : List (code1481.Vertex × code1481.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1481.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1481.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1481.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1481.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1481.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1481.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1481.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1481.extra 2))⟩), (Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1481.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1481.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1481.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1481.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1481.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1481.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1481.extra 4))⟩, Sum.inl 3)]

private theorem increasing1481 : MostafaCompact.increasing (vertices1481.toList.map (vertexKey code1481)) = true := Eq.refl true

private theorem verticesChecked1481 : (letI := codeOrder code1481; vertexVector code1481.Vertex) = vertices1481 :=
  vertexVector_of_increasing code1481 vertices1481 increasing1481

private theorem edgesChecked1481 : ((orderedEdges code1481) == edges1481) = true := Eq.refl true

private theorem adjRaw1481 : ((predecessorsFrom code1481 vertices1481 edges1481).toList == adj1481.toList) = true := Eq.refl true

private theorem adjChecked1481 : (letI := codeOrder code1481; indexedPredecessors code1481.graph) = adj1481 := by
  rw [← predecessorsFrom_eq, verticesChecked1481, beq_iff_eq.mp edgesChecked1481]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1481)

private theorem serial1481 : serialCode code1481 = [16, 288, 312, 560, 563] := Eq.refl [16, 288, 312, 560, 563]

private theorem decoded1481 : decodeKey 4 [16, 288, 312, 560, 563] = some code1481 := by
  rw [← serial1481]
  exact decodeKey_serial code1481 (by decide) (by decide +kernel)

private def code1482 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 8, 1, 2].get⟩

private def adj1482 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 11, 14], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 12], [2, 11], [3, 10], [9, 13], [12, 14], [3, 13]]

private def witness1482 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 1), (3, 1), (4, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 1), (2, 1), (3, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (6, 2), (1, 1), (2, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (4, 1), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (6, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 2), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (0, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 2), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (5, 1), (1, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (2, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1482 : Vector Nat 15 := #v[0, 65, 58, 50, 44, 38, 32, 28, 32, 28, 12, 10, 31, 36, 42]

private theorem bfs1482 : bfsCheck 15 (adjData adj1482) (witnessData witness1482) = true := Eq.refl true

private theorem scores1482 : scoresCheck 15 2 (witnessData witness1482) scaled1482.toList = true := Eq.refl true

private theorem margin1482 : marginCheck 15 (adjData adj1482) scaled1482.toList = true := Eq.refl true

private def vertices1482 : Vector code1482.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1482.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1482.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1482.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1482.extra 2))⟩]

private def edges1482 : List (code1482.Vertex × code1482.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1482.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1482.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1482.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1482.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1482.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1482.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1482.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1482.extra 2))⟩), (Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1482.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1482.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1482.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1482.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1482.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1482.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1482.extra 4))⟩, Sum.inl 3)]

private theorem increasing1482 : MostafaCompact.increasing (vertices1482.toList.map (vertexKey code1482)) = true := Eq.refl true

private theorem verticesChecked1482 : (letI := codeOrder code1482; vertexVector code1482.Vertex) = vertices1482 :=
  vertexVector_of_increasing code1482 vertices1482 increasing1482

private theorem edgesChecked1482 : ((orderedEdges code1482) == edges1482) = true := Eq.refl true

private theorem adjRaw1482 : ((predecessorsFrom code1482 vertices1482 edges1482).toList == adj1482.toList) = true := Eq.refl true

private theorem adjChecked1482 : (letI := codeOrder code1482; indexedPredecessors code1482.graph) = adj1482 := by
  rw [← predecessorsFrom_eq, verticesChecked1482, beq_iff_eq.mp edgesChecked1482]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1482)

private theorem serial1482 : serialCode code1482 = [16, 288, 312, 561, 562] := Eq.refl [16, 288, 312, 561, 562]

private theorem decoded1482 : decodeKey 4 [16, 288, 312, 561, 562] = some code1482 := by
  rw [← serial1482]
  exact decodeKey_serial code1482 (by decide) (by decide +kernel)

private def code1483 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 9, 0, 2].get⟩

private def adj1483 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 10, 14], [1, 5], [4, 6], [5, 7], [6, 8], [7, 11], [2, 10], [3, 9], [8, 12], [11, 13], [12, 14], [3, 13]]

private def witness1483 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (3, 1), (4, 2), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 2), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (1, 1), (2, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (5, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 3), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (7, 3), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (0, 1), (1, 1), (6, 2), (5, 2), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 2), (5, 2), (6, 2), (7, 3), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1483 : Vector Nat 15 := #v[0, 201, 191, 176, 138, 120, 102, 86, 80, 20, 17, 87, 102, 120, 138]

private theorem bfs1483 : bfsCheck 15 (adjData adj1483) (witnessData witness1483) = true := Eq.refl true

private theorem scores1483 : scoresCheck 15 6 (witnessData witness1483) scaled1483.toList = true := Eq.refl true

private theorem margin1483 : marginCheck 15 (adjData adj1483) scaled1483.toList = true := Eq.refl true

private def vertices1483 : Vector code1483.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1483.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1483.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨8, by decide⟩ : Fin (code1483.extra 2))⟩]

private def edges1483 : List (code1483.Vertex × code1483.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1483.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1483.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1483.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1483.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1483.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1483.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1483.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1483.extra 2))⟩), (Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inr ⟨2, (⟨8, by decide⟩ : Fin (code1483.extra 2))⟩), (Sum.inr ⟨2, (⟨8, by decide⟩ : Fin (code1483.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1483.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1483.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1483.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1483.extra 4))⟩, Sum.inl 3)]

private theorem increasing1483 : MostafaCompact.increasing (vertices1483.toList.map (vertexKey code1483)) = true := Eq.refl true

private theorem verticesChecked1483 : (letI := codeOrder code1483; vertexVector code1483.Vertex) = vertices1483 :=
  vertexVector_of_increasing code1483 vertices1483 increasing1483

private theorem edgesChecked1483 : ((orderedEdges code1483) == edges1483) = true := Eq.refl true

private theorem adjRaw1483 : ((predecessorsFrom code1483 vertices1483 edges1483).toList == adj1483.toList) = true := Eq.refl true

private theorem adjChecked1483 : (letI := codeOrder code1483; indexedPredecessors code1483.graph) = adj1483 := by
  rw [← predecessorsFrom_eq, verticesChecked1483, beq_iff_eq.mp edgesChecked1483]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1483)

private theorem serial1483 : serialCode code1483 = [16, 288, 313, 560, 562] := Eq.refl [16, 288, 313, 560, 562]

private theorem decoded1483 : decodeKey 4 [16, 288, 313, 560, 562] = some code1483 := by
  rw [← serial1483]
  exact decodeKey_serial code1483 (by decide) (by decide +kernel)

private def code1484 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 9, 1, 1].get⟩

private def adj1484 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 10, 14], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [7, 11], [2, 3], [9, 12], [11, 13], [12, 14], [3, 13]]

private def witness1484 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 1), (3, 1), (7, 1), (7, 2), (6, 2), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 1), (2, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (6, 1), (1, 1), (6, 2), (5, 2), (4, 2), (3, 2)], #v[(4, 2), (3, 2), (2, 2), (0, 1), (4, 2), (5, 2), (6, 2), (6, 1), (1, 1), (5, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(4, 1), (3, 1), (4, 1), (6, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (1, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (0, 1), (6, 1), (2, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (6, 1), (0, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (2, 2), (6, 1), (0, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (6, 2), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (1, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (5, 2), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 2), (1, 1), (5, 2), (6, 2), (6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1484 : Vector Nat 15 := #v[0, 64, 53, 47, 46, 42, 38, 34, 19, 32, 19, 32, 34, 38, 42]

private theorem bfs1484 : bfsCheck 15 (adjData adj1484) (witnessData witness1484) = true := Eq.refl true

private theorem scores1484 : scoresCheck 15 2 (witnessData witness1484) scaled1484.toList = true := Eq.refl true

private theorem margin1484 : marginCheck 15 (adjData adj1484) scaled1484.toList = true := Eq.refl true

private def vertices1484 : Vector code1484.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1484.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1484.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨8, by decide⟩ : Fin (code1484.extra 2))⟩]

private def edges1484 : List (code1484.Vertex × code1484.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1484.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1484.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1484.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1484.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1484.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1484.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1484.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1484.extra 2))⟩), (Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inr ⟨2, (⟨8, by decide⟩ : Fin (code1484.extra 2))⟩), (Sum.inr ⟨2, (⟨8, by decide⟩ : Fin (code1484.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1484.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1484.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1484.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1484.extra 4))⟩, Sum.inl 3)]

private theorem increasing1484 : MostafaCompact.increasing (vertices1484.toList.map (vertexKey code1484)) = true := Eq.refl true

private theorem verticesChecked1484 : (letI := codeOrder code1484; vertexVector code1484.Vertex) = vertices1484 :=
  vertexVector_of_increasing code1484 vertices1484 increasing1484

private theorem edgesChecked1484 : ((orderedEdges code1484) == edges1484) = true := Eq.refl true

private theorem adjRaw1484 : ((predecessorsFrom code1484 vertices1484 edges1484).toList == adj1484.toList) = true := Eq.refl true

private theorem adjChecked1484 : (letI := codeOrder code1484; indexedPredecessors code1484.graph) = adj1484 := by
  rw [← predecessorsFrom_eq, verticesChecked1484, beq_iff_eq.mp edgesChecked1484]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1484)

private theorem serial1484 : serialCode code1484 = [16, 288, 313, 561, 561] := Eq.refl [16, 288, 313, 561, 561]

private theorem decoded1484 : decodeKey 4 [16, 288, 313, 561, 561] = some code1484 := by
  rw [← serial1484]
  exact decodeKey_serial code1484 (by decide) (by decide +kernel)

private def code1485 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 0, 9].get⟩

private def adj1485 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 5, 14], [1, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1485 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (5, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1485 : Vector Nat 15 := #v[0, 28, 66, 22, 66, 22, 48, 40, 32, 24, 20, 24, 32, 40, 48]

private theorem bfs1485 : bfsCheck 15 (adjData adj1485) (witnessData witness1485) = true := Eq.refl true

private theorem scores1485 : scoresCheck 15 2 (witnessData witness1485) scaled1485.toList = true := Eq.refl true

private theorem margin1485 : marginCheck 15 (adjData adj1485) scaled1485.toList = true := Eq.refl true

private def vertices1485 : Vector code1485.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1485.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1485.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1485.extra 4))⟩]

private def edges1485 : List (code1485.Vertex × code1485.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1485.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1485.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1485.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1485.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1485.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1485.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1485.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1485.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1485.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1485.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1485.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1485.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1485.extra 4))⟩), (Sum.inr ⟨4, (⟨8, by decide⟩ : Fin (code1485.extra 4))⟩, Sum.inl 3)]

private theorem increasing1485 : MostafaCompact.increasing (vertices1485.toList.map (vertexKey code1485)) = true := Eq.refl true

private theorem verticesChecked1485 : (letI := codeOrder code1485; vertexVector code1485.Vertex) = vertices1485 :=
  vertexVector_of_increasing code1485 vertices1485 increasing1485

private theorem edgesChecked1485 : ((orderedEdges code1485) == edges1485) = true := Eq.refl true

private theorem adjRaw1485 : ((predecessorsFrom code1485 vertices1485 edges1485).toList == adj1485.toList) = true := Eq.refl true

private theorem adjChecked1485 : (letI := codeOrder code1485; indexedPredecessors code1485.graph) = adj1485 := by
  rw [← predecessorsFrom_eq, verticesChecked1485, beq_iff_eq.mp edgesChecked1485]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1485)

private theorem serial1485 : serialCode code1485 = [16, 289, 305, 560, 569] := Eq.refl [16, 289, 305, 560, 569]

private theorem decoded1485 : decodeKey 4 [16, 289, 305, 560, 569] = some code1485 := by
  rw [← serial1485]
  exact decodeKey_serial code1485 (by decide) (by decide +kernel)

private def code1486 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 1, 8].get⟩

private def adj1486 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [5, 6, 14], [1, 4], [2, 4], [2, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1486 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (6, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (5, 1), (6, 2), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 2), (2, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1486 : Vector Nat 15 := #v[0, 36, 60, 26, 60, 26, 28, 44, 36, 28, 22, 22, 28, 36, 44]

private theorem bfs1486 : bfsCheck 15 (adjData adj1486) (witnessData witness1486) = true := Eq.refl true

private theorem scores1486 : scoresCheck 15 2 (witnessData witness1486) scaled1486.toList = true := Eq.refl true

private theorem margin1486 : marginCheck 15 (adjData adj1486) scaled1486.toList = true := Eq.refl true

private def vertices1486 : Vector code1486.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1486.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1486.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1486.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1486.extra 4))⟩]

private def edges1486 : List (code1486.Vertex × code1486.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1486.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1486.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1486.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1486.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1486.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1486.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1486.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1486.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1486.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1486.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1486.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1486.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1486.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1486.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code1486.extra 4))⟩, Sum.inl 3)]

private theorem increasing1486 : MostafaCompact.increasing (vertices1486.toList.map (vertexKey code1486)) = true := Eq.refl true

private theorem verticesChecked1486 : (letI := codeOrder code1486; vertexVector code1486.Vertex) = vertices1486 :=
  vertexVector_of_increasing code1486 vertices1486 increasing1486

private theorem edgesChecked1486 : ((orderedEdges code1486) == edges1486) = true := Eq.refl true

private theorem adjRaw1486 : ((predecessorsFrom code1486 vertices1486 edges1486).toList == adj1486.toList) = true := Eq.refl true

private theorem adjChecked1486 : (letI := codeOrder code1486; indexedPredecessors code1486.graph) = adj1486 := by
  rw [← predecessorsFrom_eq, verticesChecked1486, beq_iff_eq.mp edgesChecked1486]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1486)

private theorem serial1486 : serialCode code1486 = [16, 289, 305, 561, 568] := Eq.refl [16, 289, 305, 561, 568]

private theorem decoded1486 : decodeKey 4 [16, 289, 305, 561, 568] = some code1486 := by
  rw [← serial1486]
  exact decodeKey_serial code1486 (by decide) (by decide +kernel)

private def code1487 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 1, 2, 7].get⟩

private def adj1487 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 6, 8], [1, 2], [5, 7, 14], [1, 4], [2, 7], [4, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1487 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (5, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (5, 1), (6, 2), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1487 : Vector Nat 15 := #v[0, 42, 56, 29, 56, 29, 22, 22, 40, 32, 25, 22, 25, 32, 40]

private theorem bfs1487 : bfsCheck 15 (adjData adj1487) (witnessData witness1487) = true := Eq.refl true

private theorem scores1487 : scoresCheck 15 2 (witnessData witness1487) scaled1487.toList = true := Eq.refl true

private theorem margin1487 : marginCheck 15 (adjData adj1487) scaled1487.toList = true := Eq.refl true

private def vertices1487 : Vector code1487.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1487.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1487.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1487.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1487.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1487.extra 4))⟩]

private def edges1487 : List (code1487.Vertex × code1487.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1487.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1487.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1487.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1487.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1487.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1487.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1487.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1487.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1487.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1487.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1487.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1487.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1487.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1487.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1487.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1487.extra 4))⟩, Sum.inl 3)]

private theorem increasing1487 : MostafaCompact.increasing (vertices1487.toList.map (vertexKey code1487)) = true := Eq.refl true

private theorem verticesChecked1487 : (letI := codeOrder code1487; vertexVector code1487.Vertex) = vertices1487 :=
  vertexVector_of_increasing code1487 vertices1487 increasing1487

private theorem edgesChecked1487 : ((orderedEdges code1487) == edges1487) = true := Eq.refl true

private theorem adjRaw1487 : ((predecessorsFrom code1487 vertices1487 edges1487).toList == adj1487.toList) = true := Eq.refl true

private theorem adjChecked1487 : (letI := codeOrder code1487; indexedPredecessors code1487.graph) = adj1487 := by
  rw [← predecessorsFrom_eq, verticesChecked1487, beq_iff_eq.mp edgesChecked1487]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1487)

private theorem serial1487 : serialCode code1487 = [16, 289, 305, 562, 567] := Eq.refl [16, 289, 305, 562, 567]

private theorem decoded1487 : decodeKey 4 [16, 289, 305, 562, 567] = some code1487 := by
  rw [← serial1487]
  exact decodeKey_serial code1487 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1476).take 12 = [[16, 288, 310, 561, 564], [16, 288, 310, 562, 563], [16, 288, 311, 560, 564], [16, 288, 311, 561, 563], [16, 288, 311, 562, 562], [16, 288, 312, 560, 563], [16, 288, 312, 561, 562], [16, 288, 313, 560, 562], [16, 288, 313, 561, 561], [16, 289, 305, 560, 569], [16, 289, 305, 561, 568], [16, 289, 305, 562, 567]] :=
  Eq.refl [[16, 288, 310, 561, 564], [16, 288, 310, 562, 563], [16, 288, 311, 560, 564], [16, 288, 311, 561, 563], [16, 288, 311, 562, 562], [16, 288, 312, 560, 563], [16, 288, 312, 561, 562], [16, 288, 313, 560, 562], [16, 288, 313, 561, 561], [16, 289, 305, 560, 569], [16, 289, 305, 561, 568], [16, 289, 305, 562, 567]]

theorem slice1476 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1476 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1476 (MostafaFinal.strict_of_compact code1476 adj1476 witness1476
    scaled1476 2 adjChecked1476.symm bfs1476 scores1476 margin1476)
  (scoresOn_cons decoded1477 (MostafaFinal.strict_of_compact code1477 adj1477 witness1477
    scaled1477 2 adjChecked1477.symm bfs1477 scores1477 margin1477)
  (scoresOn_cons decoded1478 (MostafaFinal.strict_of_compact code1478 adj1478 witness1478
    scaled1478 6 adjChecked1478.symm bfs1478 scores1478 margin1478)
  (scoresOn_cons decoded1479 (MostafaFinal.strict_of_compact code1479 adj1479 witness1479
    scaled1479 2 adjChecked1479.symm bfs1479 scores1479 margin1479)
  (scoresOn_cons decoded1480 (MostafaFinal.strict_of_compact code1480 adj1480 witness1480
    scaled1480 6 adjChecked1480.symm bfs1480 scores1480 margin1480)
  (scoresOn_cons decoded1481 (MostafaFinal.strict_of_compact code1481 adj1481 witness1481
    scaled1481 2 adjChecked1481.symm bfs1481 scores1481 margin1481)
  (scoresOn_cons decoded1482 (MostafaFinal.strict_of_compact code1482 adj1482 witness1482
    scaled1482 2 adjChecked1482.symm bfs1482 scores1482 margin1482)
  (scoresOn_cons decoded1483 (MostafaFinal.strict_of_compact code1483 adj1483 witness1483
    scaled1483 6 adjChecked1483.symm bfs1483 scores1483 margin1483)
  (scoresOn_cons decoded1484 (MostafaFinal.strict_of_compact code1484 adj1484 witness1484
    scaled1484 2 adjChecked1484.symm bfs1484 scores1484 margin1484)
  (scoresOn_cons decoded1485 (MostafaFinal.strict_of_compact code1485 adj1485 witness1485
    scaled1485 2 adjChecked1485.symm bfs1485 scores1485 margin1485)
  (scoresOn_cons decoded1486 (MostafaFinal.strict_of_compact code1486 adj1486 witness1486
    scaled1486 2 adjChecked1486.symm bfs1486 scores1486 margin1486)
  (scoresOn_cons decoded1487 (MostafaFinal.strict_of_compact code1487 adj1487 witness1487
    scaled1487 2 adjChecked1487.symm bfs1487 scores1487 margin1487)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1476N12
