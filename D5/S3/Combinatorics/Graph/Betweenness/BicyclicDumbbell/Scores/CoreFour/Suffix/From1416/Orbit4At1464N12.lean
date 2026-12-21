/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1464N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1464 through 1475. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1464N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1464 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 2, 6].get⟩

private def adj1464 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 8, 14], [1, 5], [4, 6], [3, 5], [2, 8], [3, 7], [2, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1464 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (6, 3), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (5, 1), (6, 3), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 2), (5, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 3), (6, 3), (5, 2), (2, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1464 : Vector Nat 15 := #v[0, 146, 198, 162, 72, 66, 76, 87, 81, 116, 88, 69, 63, 74, 100]

private theorem bfs1464 : bfsCheck 15 (adjData adj1464) (witnessData witness1464) = true := Eq.refl true

private theorem scores1464 : scoresCheck 15 6 (witnessData witness1464) scaled1464.toList = true := Eq.refl true

private theorem margin1464 : marginCheck 15 (adjData adj1464) scaled1464.toList = true := Eq.refl true

private def vertices1464 : Vector code1464.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1464.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1464.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1464.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1464.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1464.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1464.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1464.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1464.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1464.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1464.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1464.extra 4))⟩]

private def edges1464 : List (code1464.Vertex × code1464.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1464.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1464.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1464.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1464.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1464.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1464.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1464.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1464.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1464.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1464.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1464.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1464.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1464.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1464.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1464.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1464.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1464.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1464.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1464.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1464.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1464.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1464.extra 4))⟩, Sum.inl 3)]

private theorem increasing1464 : MostafaCompact.increasing (vertices1464.toList.map (vertexKey code1464)) = true := Eq.refl true

private theorem verticesChecked1464 : (letI := codeOrder code1464; vertexVector code1464.Vertex) = vertices1464 :=
  vertexVector_of_increasing code1464 vertices1464 increasing1464

private theorem edgesChecked1464 : ((orderedEdges code1464) == edges1464) = true := Eq.refl true

private theorem adjRaw1464 : ((predecessorsFrom code1464 vertices1464 edges1464).toList == adj1464.toList) = true := Eq.refl true

private theorem adjChecked1464 : (letI := codeOrder code1464; indexedPredecessors code1464.graph) = adj1464 := by
  rw [← predecessorsFrom_eq, verticesChecked1464, beq_iff_eq.mp edgesChecked1464]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1464)

private theorem serial1464 : serialCode code1464 = [16, 288, 307, 562, 566] := Eq.refl [16, 288, 307, 562, 566]

private theorem decoded1464 : decodeKey 4 [16, 288, 307, 562, 566] = some code1464 := by
  rw [← serial1464]
  exact decodeKey_serial code1464 (by decide) (by decide +kernel)

private def code1465 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 3, 5].get⟩

private def adj1465 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 7, 10], [6, 9, 14], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [3, 8], [2, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1465 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (5, 2), (3, 1), (4, 1), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1465 : Vector Nat 15 := #v[0, 50, 62, 50, 28, 26, 28, 26, 22, 22, 34, 26, 22, 22, 28]

private theorem bfs1465 : bfsCheck 15 (adjData adj1465) (witnessData witness1465) = true := Eq.refl true

private theorem scores1465 : scoresCheck 15 2 (witnessData witness1465) scaled1465.toList = true := Eq.refl true

private theorem margin1465 : marginCheck 15 (adjData adj1465) scaled1465.toList = true := Eq.refl true

private def vertices1465 : Vector code1465.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1465.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1465.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1465.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1465.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1465.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1465.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1465.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1465.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1465.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1465.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1465.extra 4))⟩]

private def edges1465 : List (code1465.Vertex × code1465.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1465.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1465.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1465.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1465.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1465.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1465.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1465.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1465.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1465.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1465.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1465.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1465.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1465.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1465.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1465.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1465.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1465.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1465.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1465.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1465.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1465.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1465.extra 4))⟩, Sum.inl 3)]

private theorem increasing1465 : MostafaCompact.increasing (vertices1465.toList.map (vertexKey code1465)) = true := Eq.refl true

private theorem verticesChecked1465 : (letI := codeOrder code1465; vertexVector code1465.Vertex) = vertices1465 :=
  vertexVector_of_increasing code1465 vertices1465 increasing1465

private theorem edgesChecked1465 : ((orderedEdges code1465) == edges1465) = true := Eq.refl true

private theorem adjRaw1465 : ((predecessorsFrom code1465 vertices1465 edges1465).toList == adj1465.toList) = true := Eq.refl true

private theorem adjChecked1465 : (letI := codeOrder code1465; indexedPredecessors code1465.graph) = adj1465 := by
  rw [← predecessorsFrom_eq, verticesChecked1465, beq_iff_eq.mp edgesChecked1465]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1465)

private theorem serial1465 : serialCode code1465 = [16, 288, 307, 563, 565] := Eq.refl [16, 288, 307, 563, 565]

private theorem decoded1465 : decodeKey 4 [16, 288, 307, 563, 565] = some code1465 := by
  rw [← serial1465]
  exact decodeKey_serial code1465 (by decide) (by decide +kernel)

private def code1466 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 4, 4].get⟩

private def adj1466 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 7, 11], [6, 10, 14], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [3, 9], [2, 12], [11, 13], [12, 14], [3, 13]]

private def witness1466 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (5, 3), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 3), (0, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1466 : Vector Nat 15 := #v[0, 152, 186, 150, 86, 80, 86, 89, 71, 65, 74, 89, 71, 65, 74]

private theorem bfs1466 : bfsCheck 15 (adjData adj1466) (witnessData witness1466) = true := Eq.refl true

private theorem scores1466 : scoresCheck 15 6 (witnessData witness1466) scaled1466.toList = true := Eq.refl true

private theorem margin1466 : marginCheck 15 (adjData adj1466) scaled1466.toList = true := Eq.refl true

private def vertices1466 : Vector code1466.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1466.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1466.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1466.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1466.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1466.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1466.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1466.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1466.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1466.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1466.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1466.extra 4))⟩]

private def edges1466 : List (code1466.Vertex × code1466.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1466.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1466.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1466.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1466.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1466.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1466.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1466.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1466.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1466.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1466.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1466.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1466.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1466.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code1466.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1466.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1466.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1466.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1466.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1466.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1466.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1466.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1466.extra 4))⟩, Sum.inl 3)]

private theorem increasing1466 : MostafaCompact.increasing (vertices1466.toList.map (vertexKey code1466)) = true := Eq.refl true

private theorem verticesChecked1466 : (letI := codeOrder code1466; vertexVector code1466.Vertex) = vertices1466 :=
  vertexVector_of_increasing code1466 vertices1466 increasing1466

private theorem edgesChecked1466 : ((orderedEdges code1466) == edges1466) = true := Eq.refl true

private theorem adjRaw1466 : ((predecessorsFrom code1466 vertices1466 edges1466).toList == adj1466.toList) = true := Eq.refl true

private theorem adjChecked1466 : (letI := codeOrder code1466; indexedPredecessors code1466.graph) = adj1466 := by
  rw [← predecessorsFrom_eq, verticesChecked1466, beq_iff_eq.mp edgesChecked1466]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1466)

private theorem serial1466 : serialCode code1466 = [16, 288, 307, 564, 564] := Eq.refl [16, 288, 307, 564, 564]

private theorem decoded1466 : decodeKey 4 [16, 288, 307, 564, 564] = some code1466 := by
  rw [← serial1466]
  exact decodeKey_serial code1466 (by decide) (by decide +kernel)

private def code1467 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 0, 7].get⟩

private def adj1467 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 7, 14], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1467 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1467 : Vector Nat 15 := #v[0, 53, 83, 73, 17, 8, 13, 27, 43, 31, 19, 12, 17, 29, 41]

private theorem bfs1467 : bfsCheck 15 (adjData adj1467) (witnessData witness1467) = true := Eq.refl true

private theorem scores1467 : scoresCheck 15 2 (witnessData witness1467) scaled1467.toList = true := Eq.refl true

private theorem margin1467 : marginCheck 15 (adjData adj1467) scaled1467.toList = true := Eq.refl true

private def vertices1467 : Vector code1467.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1467.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1467.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1467.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1467.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1467.extra 4))⟩]

private def edges1467 : List (code1467.Vertex × code1467.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1467.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1467.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1467.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1467.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1467.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1467.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1467.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1467.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1467.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1467.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1467.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1467.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1467.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1467.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1467.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1467.extra 4))⟩, Sum.inl 3)]

private theorem increasing1467 : MostafaCompact.increasing (vertices1467.toList.map (vertexKey code1467)) = true := Eq.refl true

private theorem verticesChecked1467 : (letI := codeOrder code1467; vertexVector code1467.Vertex) = vertices1467 :=
  vertexVector_of_increasing code1467 vertices1467 increasing1467

private theorem edgesChecked1467 : ((orderedEdges code1467) == edges1467) = true := Eq.refl true

private theorem adjRaw1467 : ((predecessorsFrom code1467 vertices1467 edges1467).toList == adj1467.toList) = true := Eq.refl true

private theorem adjChecked1467 : (letI := codeOrder code1467; indexedPredecessors code1467.graph) = adj1467 := by
  rw [← predecessorsFrom_eq, verticesChecked1467, beq_iff_eq.mp edgesChecked1467]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1467)

private theorem serial1467 : serialCode code1467 = [16, 288, 308, 560, 567] := Eq.refl [16, 288, 308, 560, 567]

private theorem decoded1467 : decodeKey 4 [16, 288, 308, 560, 567] = some code1467 := by
  rw [← serial1467]
  exact decodeKey_serial code1467 (by decide) (by decide +kernel)

private def code1468 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 1, 6].get⟩

private def adj1468 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 9], [7, 8, 14], [1, 5], [4, 6], [5, 7], [3, 6], [2, 3], [2, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1468 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1468 : Vector Nat 15 := #v[0, 53, 74, 62, 22, 16, 18, 27, 38, 38, 26, 18, 16, 22, 34]

private theorem bfs1468 : bfsCheck 15 (adjData adj1468) (witnessData witness1468) = true := Eq.refl true

private theorem scores1468 : scoresCheck 15 2 (witnessData witness1468) scaled1468.toList = true := Eq.refl true

private theorem margin1468 : marginCheck 15 (adjData adj1468) scaled1468.toList = true := Eq.refl true

private def vertices1468 : Vector code1468.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1468.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1468.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1468.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1468.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1468.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1468.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1468.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1468.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1468.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1468.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1468.extra 4))⟩]

private def edges1468 : List (code1468.Vertex × code1468.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1468.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1468.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1468.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1468.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1468.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1468.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1468.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1468.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1468.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1468.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1468.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1468.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1468.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1468.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1468.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1468.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1468.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1468.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1468.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1468.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1468.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1468.extra 4))⟩, Sum.inl 3)]

private theorem increasing1468 : MostafaCompact.increasing (vertices1468.toList.map (vertexKey code1468)) = true := Eq.refl true

private theorem verticesChecked1468 : (letI := codeOrder code1468; vertexVector code1468.Vertex) = vertices1468 :=
  vertexVector_of_increasing code1468 vertices1468 increasing1468

private theorem edgesChecked1468 : ((orderedEdges code1468) == edges1468) = true := Eq.refl true

private theorem adjRaw1468 : ((predecessorsFrom code1468 vertices1468 edges1468).toList == adj1468.toList) = true := Eq.refl true

private theorem adjChecked1468 : (letI := codeOrder code1468; indexedPredecessors code1468.graph) = adj1468 := by
  rw [← predecessorsFrom_eq, verticesChecked1468, beq_iff_eq.mp edgesChecked1468]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1468)

private theorem serial1468 : serialCode code1468 = [16, 288, 308, 561, 566] := Eq.refl [16, 288, 308, 561, 566]

private theorem decoded1468 : decodeKey 4 [16, 288, 308, 561, 566] = some code1468 := by
  rw [← serial1468]
  exact decodeKey_serial code1468 (by decide) (by decide +kernel)

private def code1469 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 2, 5].get⟩

private def adj1469 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 10], [7, 9, 14], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [3, 8], [2, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1469 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1469 : Vector Nat 15 := #v[0, 53, 67, 53, 26, 22, 22, 27, 30, 28, 33, 24, 20, 20, 27]

private theorem bfs1469 : bfsCheck 15 (adjData adj1469) (witnessData witness1469) = true := Eq.refl true

private theorem scores1469 : scoresCheck 15 2 (witnessData witness1469) scaled1469.toList = true := Eq.refl true

private theorem margin1469 : marginCheck 15 (adjData adj1469) scaled1469.toList = true := Eq.refl true

private def vertices1469 : Vector code1469.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1469.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1469.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1469.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1469.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1469.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1469.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1469.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1469.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1469.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1469.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1469.extra 4))⟩]

private def edges1469 : List (code1469.Vertex × code1469.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1469.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1469.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1469.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1469.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1469.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1469.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1469.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1469.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1469.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1469.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1469.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1469.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1469.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1469.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1469.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1469.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1469.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1469.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1469.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1469.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1469.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1469.extra 4))⟩, Sum.inl 3)]

private theorem increasing1469 : MostafaCompact.increasing (vertices1469.toList.map (vertexKey code1469)) = true := Eq.refl true

private theorem verticesChecked1469 : (letI := codeOrder code1469; vertexVector code1469.Vertex) = vertices1469 :=
  vertexVector_of_increasing code1469 vertices1469 increasing1469

private theorem edgesChecked1469 : ((orderedEdges code1469) == edges1469) = true := Eq.refl true

private theorem adjRaw1469 : ((predecessorsFrom code1469 vertices1469 edges1469).toList == adj1469.toList) = true := Eq.refl true

private theorem adjChecked1469 : (letI := codeOrder code1469; indexedPredecessors code1469.graph) = adj1469 := by
  rw [← predecessorsFrom_eq, verticesChecked1469, beq_iff_eq.mp edgesChecked1469]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1469)

private theorem serial1469 : serialCode code1469 = [16, 288, 308, 562, 565] := Eq.refl [16, 288, 308, 562, 565]

private theorem decoded1469 : decodeKey 4 [16, 288, 308, 562, 565] = some code1469 := by
  rw [← serial1469]
  exact decodeKey_serial code1469 (by decide) (by decide +kernel)

private def code1470 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 3, 4].get⟩

private def adj1470 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 11], [7, 10, 14], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [3, 9], [2, 12], [11, 13], [12, 14], [3, 13]]

private def witness1470 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 2), (5, 2), (4, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1470 : Vector Nat 15 := #v[0, 54, 63, 48, 29, 25, 25, 29, 27, 23, 23, 30, 24, 22, 24]

private theorem bfs1470 : bfsCheck 15 (adjData adj1470) (witnessData witness1470) = true := Eq.refl true

private theorem scores1470 : scoresCheck 15 2 (witnessData witness1470) scaled1470.toList = true := Eq.refl true

private theorem margin1470 : marginCheck 15 (adjData adj1470) scaled1470.toList = true := Eq.refl true

private def vertices1470 : Vector code1470.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1470.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1470.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1470.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1470.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1470.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1470.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1470.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1470.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1470.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1470.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1470.extra 4))⟩]

private def edges1470 : List (code1470.Vertex × code1470.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1470.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1470.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1470.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1470.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1470.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1470.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1470.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1470.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1470.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1470.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1470.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1470.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1470.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1470.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1470.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1470.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1470.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1470.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1470.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1470.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1470.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1470.extra 4))⟩, Sum.inl 3)]

private theorem increasing1470 : MostafaCompact.increasing (vertices1470.toList.map (vertexKey code1470)) = true := Eq.refl true

private theorem verticesChecked1470 : (letI := codeOrder code1470; vertexVector code1470.Vertex) = vertices1470 :=
  vertexVector_of_increasing code1470 vertices1470 increasing1470

private theorem edgesChecked1470 : ((orderedEdges code1470) == edges1470) = true := Eq.refl true

private theorem adjRaw1470 : ((predecessorsFrom code1470 vertices1470 edges1470).toList == adj1470.toList) = true := Eq.refl true

private theorem adjChecked1470 : (letI := codeOrder code1470; indexedPredecessors code1470.graph) = adj1470 := by
  rw [← predecessorsFrom_eq, verticesChecked1470, beq_iff_eq.mp edgesChecked1470]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1470)

private theorem serial1470 : serialCode code1470 = [16, 288, 308, 563, 564] := Eq.refl [16, 288, 308, 563, 564]

private theorem decoded1470 : decodeKey 4 [16, 288, 308, 563, 564] = some code1470 := by
  rw [← serial1470]
  exact decodeKey_serial code1470 (by decide) (by decide +kernel)

private def code1471 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 0, 6].get⟩

private def adj1471 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 8, 14], [1, 5], [4, 6], [5, 7], [6, 8], [3, 7], [2, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1471 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 3), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (6, 2), (7, 3), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1471 : Vector Nat 15 := #v[0, 177, 251, 224, 78, 44, 38, 63, 102, 114, 72, 38, 35, 66, 108]

private theorem bfs1471 : bfsCheck 15 (adjData adj1471) (witnessData witness1471) = true := Eq.refl true

private theorem scores1471 : scoresCheck 15 6 (witnessData witness1471) scaled1471.toList = true := Eq.refl true

private theorem margin1471 : marginCheck 15 (adjData adj1471) scaled1471.toList = true := Eq.refl true

private def vertices1471 : Vector code1471.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1471.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1471.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1471.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1471.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1471.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1471.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1471.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1471.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1471.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1471.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1471.extra 4))⟩]

private def edges1471 : List (code1471.Vertex × code1471.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1471.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1471.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1471.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1471.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1471.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1471.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1471.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1471.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1471.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1471.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1471.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1471.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1471.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1471.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1471.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1471.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1471.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1471.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1471.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1471.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1471.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1471.extra 4))⟩, Sum.inl 3)]

private theorem increasing1471 : MostafaCompact.increasing (vertices1471.toList.map (vertexKey code1471)) = true := Eq.refl true

private theorem verticesChecked1471 : (letI := codeOrder code1471; vertexVector code1471.Vertex) = vertices1471 :=
  vertexVector_of_increasing code1471 vertices1471 increasing1471

private theorem edgesChecked1471 : ((orderedEdges code1471) == edges1471) = true := Eq.refl true

private theorem adjRaw1471 : ((predecessorsFrom code1471 vertices1471 edges1471).toList == adj1471.toList) = true := Eq.refl true

private theorem adjChecked1471 : (letI := codeOrder code1471; indexedPredecessors code1471.graph) = adj1471 := by
  rw [← predecessorsFrom_eq, verticesChecked1471, beq_iff_eq.mp edgesChecked1471]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1471)

private theorem serial1471 : serialCode code1471 = [16, 288, 309, 560, 566] := Eq.refl [16, 288, 309, 560, 566]

private theorem decoded1471 : decodeKey 4 [16, 288, 309, 560, 566] = some code1471 := by
  rw [← serial1471]
  exact decodeKey_serial code1471 (by decide) (by decide +kernel)

private def code1472 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 1, 5].get⟩

private def adj1472 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 10], [8, 9, 14], [1, 5], [4, 6], [5, 7], [6, 9], [2, 3], [3, 7], [2, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness1472 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 2), (3, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1472 : Vector Nat 15 := #v[0, 58, 73, 62, 28, 20, 18, 22, 38, 32, 32, 20, 14, 17, 28]

private theorem bfs1472 : bfsCheck 15 (adjData adj1472) (witnessData witness1472) = true := Eq.refl true

private theorem scores1472 : scoresCheck 15 2 (witnessData witness1472) scaled1472.toList = true := Eq.refl true

private theorem margin1472 : marginCheck 15 (adjData adj1472) scaled1472.toList = true := Eq.refl true

private def vertices1472 : Vector code1472.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1472.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1472.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1472.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1472.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1472.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1472.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1472.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1472.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1472.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1472.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1472.extra 4))⟩]

private def edges1472 : List (code1472.Vertex × code1472.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1472.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1472.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1472.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1472.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1472.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1472.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1472.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1472.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1472.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1472.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1472.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1472.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1472.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1472.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1472.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1472.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1472.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1472.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1472.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1472.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1472.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1472.extra 4))⟩, Sum.inl 3)]

private theorem increasing1472 : MostafaCompact.increasing (vertices1472.toList.map (vertexKey code1472)) = true := Eq.refl true

private theorem verticesChecked1472 : (letI := codeOrder code1472; vertexVector code1472.Vertex) = vertices1472 :=
  vertexVector_of_increasing code1472 vertices1472 increasing1472

private theorem edgesChecked1472 : ((orderedEdges code1472) == edges1472) = true := Eq.refl true

private theorem adjRaw1472 : ((predecessorsFrom code1472 vertices1472 edges1472).toList == adj1472.toList) = true := Eq.refl true

private theorem adjChecked1472 : (letI := codeOrder code1472; indexedPredecessors code1472.graph) = adj1472 := by
  rw [← predecessorsFrom_eq, verticesChecked1472, beq_iff_eq.mp edgesChecked1472]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1472)

private theorem serial1472 : serialCode code1472 = [16, 288, 309, 561, 565] := Eq.refl [16, 288, 309, 561, 565]

private theorem decoded1472 : decodeKey 4 [16, 288, 309, 561, 565] = some code1472 := by
  rw [← serial1472]
  exact decodeKey_serial code1472 (by decide) (by decide +kernel)

private def code1473 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 2, 4].get⟩

private def adj1473 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 11], [9, 10, 14], [1, 5], [4, 6], [5, 7], [6, 10], [2, 9], [3, 8], [3, 7], [2, 12], [11, 13], [12, 14], [3, 13]]

private def witness1473 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (1, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (1, 1), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 3), (2, 1), (3, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (6, 3), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1473 : Vector Nat 15 := #v[0, 174, 197, 158, 95, 76, 70, 77, 91, 85, 96, 83, 61, 55, 68]

private theorem bfs1473 : bfsCheck 15 (adjData adj1473) (witnessData witness1473) = true := Eq.refl true

private theorem scores1473 : scoresCheck 15 6 (witnessData witness1473) scaled1473.toList = true := Eq.refl true

private theorem margin1473 : marginCheck 15 (adjData adj1473) scaled1473.toList = true := Eq.refl true

private def vertices1473 : Vector code1473.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1473.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1473.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1473.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1473.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1473.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1473.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1473.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1473.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1473.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1473.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1473.extra 4))⟩]

private def edges1473 : List (code1473.Vertex × code1473.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1473.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1473.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1473.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1473.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1473.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1473.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1473.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1473.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1473.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1473.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1473.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1473.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1473.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1473.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1473.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1473.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1473.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1473.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1473.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1473.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1473.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1473.extra 4))⟩, Sum.inl 3)]

private theorem increasing1473 : MostafaCompact.increasing (vertices1473.toList.map (vertexKey code1473)) = true := Eq.refl true

private theorem verticesChecked1473 : (letI := codeOrder code1473; vertexVector code1473.Vertex) = vertices1473 :=
  vertexVector_of_increasing code1473 vertices1473 increasing1473

private theorem edgesChecked1473 : ((orderedEdges code1473) == edges1473) = true := Eq.refl true

private theorem adjRaw1473 : ((predecessorsFrom code1473 vertices1473 edges1473).toList == adj1473.toList) = true := Eq.refl true

private theorem adjChecked1473 : (letI := codeOrder code1473; indexedPredecessors code1473.graph) = adj1473 := by
  rw [← predecessorsFrom_eq, verticesChecked1473, beq_iff_eq.mp edgesChecked1473]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1473)

private theorem serial1473 : serialCode code1473 = [16, 288, 309, 562, 564] := Eq.refl [16, 288, 309, 562, 564]

private theorem decoded1473 : decodeKey 4 [16, 288, 309, 562, 564] = some code1473 := by
  rw [← serial1473]
  exact decodeKey_serial code1473 (by decide) (by decide +kernel)

private def code1474 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 5, 3, 3].get⟩

private def adj1474 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 8, 12], [10, 11, 14], [1, 5], [4, 6], [5, 7], [6, 11], [2, 9], [8, 10], [3, 9], [3, 7], [2, 13], [12, 14], [3, 13]]

private def witness1474 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (3, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (1, 1), (2, 1), (3, 1), (5, 2), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (0, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (4, 2), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1474 : Vector Nat 15 := #v[0, 58, 61, 47, 34, 28, 26, 28, 26, 22, 22, 32, 26, 22, 22]

private theorem bfs1474 : bfsCheck 15 (adjData adj1474) (witnessData witness1474) = true := Eq.refl true

private theorem scores1474 : scoresCheck 15 2 (witnessData witness1474) scaled1474.toList = true := Eq.refl true

private theorem margin1474 : marginCheck 15 (adjData adj1474) scaled1474.toList = true := Eq.refl true

private def vertices1474 : Vector code1474.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1474.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1474.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1474.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1474.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1474.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1474.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1474.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1474.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1474.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1474.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1474.extra 4))⟩]

private def edges1474 : List (code1474.Vertex × code1474.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1474.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1474.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1474.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1474.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1474.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1474.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1474.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1474.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1474.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1474.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1474.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1474.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1474.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1474.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1474.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1474.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1474.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1474.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1474.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1474.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1474.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1474.extra 4))⟩, Sum.inl 3)]

private theorem increasing1474 : MostafaCompact.increasing (vertices1474.toList.map (vertexKey code1474)) = true := Eq.refl true

private theorem verticesChecked1474 : (letI := codeOrder code1474; vertexVector code1474.Vertex) = vertices1474 :=
  vertexVector_of_increasing code1474 vertices1474 increasing1474

private theorem edgesChecked1474 : ((orderedEdges code1474) == edges1474) = true := Eq.refl true

private theorem adjRaw1474 : ((predecessorsFrom code1474 vertices1474 edges1474).toList == adj1474.toList) = true := Eq.refl true

private theorem adjChecked1474 : (letI := codeOrder code1474; indexedPredecessors code1474.graph) = adj1474 := by
  rw [← predecessorsFrom_eq, verticesChecked1474, beq_iff_eq.mp edgesChecked1474]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1474)

private theorem serial1474 : serialCode code1474 = [16, 288, 309, 563, 563] := Eq.refl [16, 288, 309, 563, 563]

private theorem decoded1474 : decodeKey 4 [16, 288, 309, 563, 563] = some code1474 := by
  rw [← serial1474]
  exact decodeKey_serial code1474 (by decide) (by decide +kernel)

private def code1475 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 6, 0, 5].get⟩

private def adj1475 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 3, 9], [2, 13, 14], [1, 5], [4, 6], [5, 7], [6, 8], [7, 14], [2, 10], [9, 11], [10, 12], [11, 13], [3, 12], [3, 8]]

private def witness1475 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1475 : Vector Nat 15 := #v[0, 63, 81, 73, 33, 21, 14, 17, 27, 31, 15, 6, 13, 29, 39]

private theorem bfs1475 : bfsCheck 15 (adjData adj1475) (witnessData witness1475) = true := Eq.refl true

private theorem scores1475 : scoresCheck 15 2 (witnessData witness1475) scaled1475.toList = true := Eq.refl true

private theorem margin1475 : marginCheck 15 (adjData adj1475) scaled1475.toList = true := Eq.refl true

private def vertices1475 : Vector code1475.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1475.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1475.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1475.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1475.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1475.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1475.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1475.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1475.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1475.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1475.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1475.extra 2))⟩]

private def edges1475 : List (code1475.Vertex × code1475.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1475.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1475.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1475.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1475.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1475.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1475.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1475.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1475.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1475.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1475.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1475.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1475.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1475.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1475.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1475.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1475.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1475.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1475.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1475.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1475.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1475.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1475.extra 4))⟩, Sum.inl 3)]

private theorem increasing1475 : MostafaCompact.increasing (vertices1475.toList.map (vertexKey code1475)) = true := Eq.refl true

private theorem verticesChecked1475 : (letI := codeOrder code1475; vertexVector code1475.Vertex) = vertices1475 :=
  vertexVector_of_increasing code1475 vertices1475 increasing1475

private theorem edgesChecked1475 : ((orderedEdges code1475) == edges1475) = true := Eq.refl true

private theorem adjRaw1475 : ((predecessorsFrom code1475 vertices1475 edges1475).toList == adj1475.toList) = true := Eq.refl true

private theorem adjChecked1475 : (letI := codeOrder code1475; indexedPredecessors code1475.graph) = adj1475 := by
  rw [← predecessorsFrom_eq, verticesChecked1475, beq_iff_eq.mp edgesChecked1475]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1475)

private theorem serial1475 : serialCode code1475 = [16, 288, 310, 560, 565] := Eq.refl [16, 288, 310, 560, 565]

private theorem decoded1475 : decodeKey 4 [16, 288, 310, 560, 565] = some code1475 := by
  rw [← serial1475]
  exact decodeKey_serial code1475 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1464).take 12 = [[16, 288, 307, 562, 566], [16, 288, 307, 563, 565], [16, 288, 307, 564, 564], [16, 288, 308, 560, 567], [16, 288, 308, 561, 566], [16, 288, 308, 562, 565], [16, 288, 308, 563, 564], [16, 288, 309, 560, 566], [16, 288, 309, 561, 565], [16, 288, 309, 562, 564], [16, 288, 309, 563, 563], [16, 288, 310, 560, 565]] :=
  Eq.refl [[16, 288, 307, 562, 566], [16, 288, 307, 563, 565], [16, 288, 307, 564, 564], [16, 288, 308, 560, 567], [16, 288, 308, 561, 566], [16, 288, 308, 562, 565], [16, 288, 308, 563, 564], [16, 288, 309, 560, 566], [16, 288, 309, 561, 565], [16, 288, 309, 562, 564], [16, 288, 309, 563, 563], [16, 288, 310, 560, 565]]

theorem slice1464 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1464 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1464 (MostafaFinal.strict_of_compact code1464 adj1464 witness1464
    scaled1464 6 adjChecked1464.symm bfs1464 scores1464 margin1464)
  (scoresOn_cons decoded1465 (MostafaFinal.strict_of_compact code1465 adj1465 witness1465
    scaled1465 2 adjChecked1465.symm bfs1465 scores1465 margin1465)
  (scoresOn_cons decoded1466 (MostafaFinal.strict_of_compact code1466 adj1466 witness1466
    scaled1466 6 adjChecked1466.symm bfs1466 scores1466 margin1466)
  (scoresOn_cons decoded1467 (MostafaFinal.strict_of_compact code1467 adj1467 witness1467
    scaled1467 2 adjChecked1467.symm bfs1467 scores1467 margin1467)
  (scoresOn_cons decoded1468 (MostafaFinal.strict_of_compact code1468 adj1468 witness1468
    scaled1468 2 adjChecked1468.symm bfs1468 scores1468 margin1468)
  (scoresOn_cons decoded1469 (MostafaFinal.strict_of_compact code1469 adj1469 witness1469
    scaled1469 2 adjChecked1469.symm bfs1469 scores1469 margin1469)
  (scoresOn_cons decoded1470 (MostafaFinal.strict_of_compact code1470 adj1470 witness1470
    scaled1470 2 adjChecked1470.symm bfs1470 scores1470 margin1470)
  (scoresOn_cons decoded1471 (MostafaFinal.strict_of_compact code1471 adj1471 witness1471
    scaled1471 6 adjChecked1471.symm bfs1471 scores1471 margin1471)
  (scoresOn_cons decoded1472 (MostafaFinal.strict_of_compact code1472 adj1472 witness1472
    scaled1472 2 adjChecked1472.symm bfs1472 scores1472 margin1472)
  (scoresOn_cons decoded1473 (MostafaFinal.strict_of_compact code1473 adj1473 witness1473
    scaled1473 6 adjChecked1473.symm bfs1473 scores1473 margin1473)
  (scoresOn_cons decoded1474 (MostafaFinal.strict_of_compact code1474 adj1474 witness1474
    scaled1474 2 adjChecked1474.symm bfs1474 scores1474 margin1474)
  (scoresOn_cons decoded1475 (MostafaFinal.strict_of_compact code1475 adj1475 witness1475
    scaled1475 2 adjChecked1475.symm bfs1475 scores1475 margin1475)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1464N12
