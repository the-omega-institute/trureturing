/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1524N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1524 through 1535. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1524N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1524 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 5, 0, 4].get⟩

private def adj1524 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [4, 5, 11], [1, 5], [2, 10, 14], [2, 3], [1, 7], [6, 8], [7, 9], [8, 10], [4, 9], [2, 12], [11, 13], [12, 14], [4, 13]]

private def witness1524 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 3), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (6, 1), (7, 3), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (4, 2), (7, 3), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1524 : Vector Nat 15 := #v[0, 150, 221, 141, 200, 159, 74, 68, 81, 99, 120, 69, 26, 23, 63]

private theorem bfs1524 : bfsCheck 15 (adjData adj1524) (witnessData witness1524) = true := Eq.refl true

private theorem scores1524 : scoresCheck 15 6 (witnessData witness1524) scaled1524.toList = true := Eq.refl true

private theorem margin1524 : marginCheck 15 (adjData adj1524) scaled1524.toList = true := Eq.refl true

private def vertices1524 : Vector code1524.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1524.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1524.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1524.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1524.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1524.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1524.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1524.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1524.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1524.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1524.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1524.extra 4))⟩]

private def edges1524 : List (code1524.Vertex × code1524.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1524.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1524.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1524.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1524.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1524.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1524.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1524.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1524.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1524.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1524.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1524.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1524.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1524.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1524.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1524.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1524.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1524.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1524.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1524.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1524.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1524.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1524.extra 4))⟩, Sum.inl 3)]

private theorem increasing1524 : MostafaCompact.increasing (vertices1524.toList.map (vertexKey code1524)) = true := Eq.refl true

private theorem verticesChecked1524 : (letI := codeOrder code1524; vertexVector code1524.Vertex) = vertices1524 :=
  vertexVector_of_increasing code1524 vertices1524 increasing1524

private theorem edgesChecked1524 : ((orderedEdges code1524) == edges1524) = true := Eq.refl true

private theorem adjRaw1524 : ((predecessorsFrom code1524 vertices1524 edges1524).toList == adj1524.toList) = true := Eq.refl true

private theorem adjChecked1524 : (letI := codeOrder code1524; indexedPredecessors code1524.graph) = adj1524 := by
  rw [← predecessorsFrom_eq, verticesChecked1524, beq_iff_eq.mp edgesChecked1524]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1524)

private theorem serial1524 : serialCode code1524 = [16, 290, 309, 560, 564] := Eq.refl [16, 290, 309, 560, 564]

private theorem decoded1524 : decodeKey 4 [16, 290, 309, 560, 564] = some code1524 := by
  rw [← serial1524]
  exact decodeKey_serial code1524 (by decide) (by decide +kernel)

private def code1525 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 5, 1, 3].get⟩

private def adj1525 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 10, 12], [1, 5], [10, 11, 14], [2, 3], [1, 7], [6, 8], [7, 9], [8, 11], [2, 4], [4, 9], [2, 13], [12, 14], [4, 13]]

private def witness1525 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 1), (6, 1), (6, 2), (5, 2), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (4, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1525 : Vector Nat 15 := #v[0, 52, 61, 46, 52, 50, 30, 28, 30, 34, 31, 38, 18, 11, 15]

private theorem bfs1525 : bfsCheck 15 (adjData adj1525) (witnessData witness1525) = true := Eq.refl true

private theorem scores1525 : scoresCheck 15 2 (witnessData witness1525) scaled1525.toList = true := Eq.refl true

private theorem margin1525 : marginCheck 15 (adjData adj1525) scaled1525.toList = true := Eq.refl true

private def vertices1525 : Vector code1525.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1525.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1525.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1525.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1525.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1525.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1525.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1525.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1525.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1525.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1525.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1525.extra 4))⟩]

private def edges1525 : List (code1525.Vertex × code1525.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1525.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1525.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1525.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1525.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1525.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1525.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1525.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1525.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1525.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1525.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1525.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1525.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1525.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1525.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1525.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1525.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1525.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1525.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1525.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1525.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1525.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1525.extra 4))⟩, Sum.inl 3)]

private theorem increasing1525 : MostafaCompact.increasing (vertices1525.toList.map (vertexKey code1525)) = true := Eq.refl true

private theorem verticesChecked1525 : (letI := codeOrder code1525; vertexVector code1525.Vertex) = vertices1525 :=
  vertexVector_of_increasing code1525 vertices1525 increasing1525

private theorem edgesChecked1525 : ((orderedEdges code1525) == edges1525) = true := Eq.refl true

private theorem adjRaw1525 : ((predecessorsFrom code1525 vertices1525 edges1525).toList == adj1525.toList) = true := Eq.refl true

private theorem adjChecked1525 : (letI := codeOrder code1525; indexedPredecessors code1525.graph) = adj1525 := by
  rw [← predecessorsFrom_eq, verticesChecked1525, beq_iff_eq.mp edgesChecked1525]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1525)

private theorem serial1525 : serialCode code1525 = [16, 290, 309, 561, 563] := Eq.refl [16, 290, 309, 561, 563]

private theorem decoded1525 : decodeKey 4 [16, 290, 309, 561, 563] = some code1525 := by
  rw [← serial1525]
  exact decodeKey_serial code1525 (by decide) (by decide +kernel)

private def code1526 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 5, 2, 2].get⟩

private def adj1526 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 10, 13], [1, 5], [11, 12, 14], [2, 3], [1, 7], [6, 8], [7, 9], [8, 12], [2, 11], [4, 10], [4, 9], [2, 14], [4, 13]]

private def witness1526 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 3), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 3), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 1), (5, 1), (6, 3), (5, 2), (1, 1), (2, 1), (4, 2), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (6, 3), (3, 1), (4, 1)], #v[(7, 3), (6, 3), (3, 2), (5, 2), (0, 1), (4, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 2), (0, 1), (3, 1), (4, 1), (5, 1), (6, 3), (2, 1), (3, 1), (5, 2), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (5, 1), (3, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (6, 3), (4, 1), (3, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1), (2, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 2), (5, 1), (2, 1), (6, 3), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 2), (6, 3), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1526 : Vector Nat 15 := #v[0, 162, 166, 138, 138, 146, 100, 94, 98, 106, 64, 58, 114, 64, 58]

private theorem bfs1526 : bfsCheck 15 (adjData adj1526) (witnessData witness1526) = true := Eq.refl true

private theorem scores1526 : scoresCheck 15 6 (witnessData witness1526) scaled1526.toList = true := Eq.refl true

private theorem margin1526 : marginCheck 15 (adjData adj1526) scaled1526.toList = true := Eq.refl true

private def vertices1526 : Vector code1526.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1526.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1526.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1526.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1526.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1526.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1526.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1526.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1526.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1526.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1526.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1526.extra 4))⟩]

private def edges1526 : List (code1526.Vertex × code1526.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1526.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1526.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1526.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1526.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1526.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1526.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1526.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1526.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1526.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1526.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1526.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1526.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1526.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1526.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1526.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1526.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1526.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1526.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1526.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1526.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1526.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1526.extra 4))⟩, Sum.inl 3)]

private theorem increasing1526 : MostafaCompact.increasing (vertices1526.toList.map (vertexKey code1526)) = true := Eq.refl true

private theorem verticesChecked1526 : (letI := codeOrder code1526; vertexVector code1526.Vertex) = vertices1526 :=
  vertexVector_of_increasing code1526 vertices1526 increasing1526

private theorem edgesChecked1526 : ((orderedEdges code1526) == edges1526) = true := Eq.refl true

private theorem adjRaw1526 : ((predecessorsFrom code1526 vertices1526 edges1526).toList == adj1526.toList) = true := Eq.refl true

private theorem adjChecked1526 : (letI := codeOrder code1526; indexedPredecessors code1526.graph) = adj1526 := by
  rw [← predecessorsFrom_eq, verticesChecked1526, beq_iff_eq.mp edgesChecked1526]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1526)

private theorem serial1526 : serialCode code1526 = [16, 290, 309, 562, 562] := Eq.refl [16, 290, 309, 562, 562]

private theorem decoded1526 : decodeKey 4 [16, 290, 309, 562, 562] = some code1526 := by
  rw [← serial1526]
  exact decodeKey_serial code1526 (by decide) (by decide +kernel)

private def code1527 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 6, 0, 3].get⟩

private def adj1527 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [4, 5, 11], [1, 5], [2, 13, 14], [2, 3], [1, 7], [6, 8], [7, 9], [8, 10], [9, 14], [2, 12], [11, 13], [4, 12], [4, 10]]

private def witness1527 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (6, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (5, 1), (4, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1527 : Vector Nat 15 := #v[0, 55, 67, 49, 61, 53, 31, 26, 27, 31, 35, 13, 2, 11, 41]

private theorem bfs1527 : bfsCheck 15 (adjData adj1527) (witnessData witness1527) = true := Eq.refl true

private theorem scores1527 : scoresCheck 15 2 (witnessData witness1527) scaled1527.toList = true := Eq.refl true

private theorem margin1527 : marginCheck 15 (adjData adj1527) scaled1527.toList = true := Eq.refl true

private def vertices1527 : Vector code1527.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1527.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1527.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1527.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1527.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1527.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1527.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1527.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1527.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1527.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1527.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1527.extra 2))⟩]

private def edges1527 : List (code1527.Vertex × code1527.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1527.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1527.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1527.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1527.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1527.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1527.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1527.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1527.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1527.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1527.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1527.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1527.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1527.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1527.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1527.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1527.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1527.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1527.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1527.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1527.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1527.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1527.extra 4))⟩, Sum.inl 3)]

private theorem increasing1527 : MostafaCompact.increasing (vertices1527.toList.map (vertexKey code1527)) = true := Eq.refl true

private theorem verticesChecked1527 : (letI := codeOrder code1527; vertexVector code1527.Vertex) = vertices1527 :=
  vertexVector_of_increasing code1527 vertices1527 increasing1527

private theorem edgesChecked1527 : ((orderedEdges code1527) == edges1527) = true := Eq.refl true

private theorem adjRaw1527 : ((predecessorsFrom code1527 vertices1527 edges1527).toList == adj1527.toList) = true := Eq.refl true

private theorem adjChecked1527 : (letI := codeOrder code1527; indexedPredecessors code1527.graph) = adj1527 := by
  rw [← predecessorsFrom_eq, verticesChecked1527, beq_iff_eq.mp edgesChecked1527]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1527)

private theorem serial1527 : serialCode code1527 = [16, 290, 310, 560, 563] := Eq.refl [16, 290, 310, 560, 563]

private theorem decoded1527 : decodeKey 4 [16, 290, 310, 560, 563] = some code1527 := by
  rw [← serial1527]
  exact decodeKey_serial code1527 (by decide) (by decide +kernel)

private def code1528 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 6, 1, 2].get⟩

private def adj1528 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 10, 12], [1, 5], [10, 13, 14], [2, 3], [1, 7], [6, 8], [7, 9], [8, 11], [2, 4], [9, 14], [2, 13], [4, 12], [4, 11]]

private def witness1528 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (6, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (3, 1), (6, 1), (6, 1), (4, 1)], #v[(4, 1), (3, 1), (6, 2), (4, 1), (4, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (3, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 2), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled1528 : Vector Nat 15 := #v[0, 57, 54, 48, 46, 50, 36, 32, 32, 34, 28, 36, 12, 10, 39]

private theorem bfs1528 : bfsCheck 15 (adjData adj1528) (witnessData witness1528) = true := Eq.refl true

private theorem scores1528 : scoresCheck 15 2 (witnessData witness1528) scaled1528.toList = true := Eq.refl true

private theorem margin1528 : marginCheck 15 (adjData adj1528) scaled1528.toList = true := Eq.refl true

private def vertices1528 : Vector code1528.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1528.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1528.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1528.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1528.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1528.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1528.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1528.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1528.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1528.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1528.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1528.extra 2))⟩]

private def edges1528 : List (code1528.Vertex × code1528.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1528.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1528.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1528.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1528.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1528.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1528.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1528.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1528.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1528.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1528.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1528.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1528.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1528.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1528.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1528.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1528.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1528.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1528.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1528.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1528.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1528.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1528.extra 4))⟩, Sum.inl 3)]

private theorem increasing1528 : MostafaCompact.increasing (vertices1528.toList.map (vertexKey code1528)) = true := Eq.refl true

private theorem verticesChecked1528 : (letI := codeOrder code1528; vertexVector code1528.Vertex) = vertices1528 :=
  vertexVector_of_increasing code1528 vertices1528 increasing1528

private theorem edgesChecked1528 : ((orderedEdges code1528) == edges1528) = true := Eq.refl true

private theorem adjRaw1528 : ((predecessorsFrom code1528 vertices1528 edges1528).toList == adj1528.toList) = true := Eq.refl true

private theorem adjChecked1528 : (letI := codeOrder code1528; indexedPredecessors code1528.graph) = adj1528 := by
  rw [← predecessorsFrom_eq, verticesChecked1528, beq_iff_eq.mp edgesChecked1528]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1528)

private theorem serial1528 : serialCode code1528 = [16, 290, 310, 561, 562] := Eq.refl [16, 290, 310, 561, 562]

private theorem decoded1528 : decodeKey 4 [16, 290, 310, 561, 562] = some code1528 := by
  rw [← serial1528]
  exact decodeKey_serial code1528 (by decide) (by decide +kernel)

private def code1529 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 7, 0, 2].get⟩

private def adj1529 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [4, 5, 11], [1, 5], [2, 12, 14], [2, 3], [1, 7], [6, 8], [7, 9], [8, 10], [9, 13], [2, 12], [4, 11], [10, 14], [4, 13]]

private def witness1529 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (6, 2), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (5, 2), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (3, 1), (4, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (6, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 3), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (6, 2), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 3), (6, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (5, 1), (5, 1), (4, 1), (6, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 2), (5, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 2), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 2), (4, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2), (0, 1), (1, 1), (4, 2), (3, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (3, 2), (6, 2), (7, 3), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1529 : Vector Nat 15 := #v[0, 177, 179, 150, 164, 156, 114, 98, 92, 96, 102, 20, 17, 111, 126]

private theorem bfs1529 : bfsCheck 15 (adjData adj1529) (witnessData witness1529) = true := Eq.refl true

private theorem scores1529 : scoresCheck 15 6 (witnessData witness1529) scaled1529.toList = true := Eq.refl true

private theorem margin1529 : marginCheck 15 (adjData adj1529) scaled1529.toList = true := Eq.refl true

private def vertices1529 : Vector code1529.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1529.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1529.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1529.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1529.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1529.extra 2))⟩]

private def edges1529 : List (code1529.Vertex × code1529.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1529.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1529.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1529.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1529.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1529.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1529.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1529.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1529.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1529.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1529.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1529.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1529.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1529.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1529.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1529.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1529.extra 4))⟩, Sum.inl 3)]

private theorem increasing1529 : MostafaCompact.increasing (vertices1529.toList.map (vertexKey code1529)) = true := Eq.refl true

private theorem verticesChecked1529 : (letI := codeOrder code1529; vertexVector code1529.Vertex) = vertices1529 :=
  vertexVector_of_increasing code1529 vertices1529 increasing1529

private theorem edgesChecked1529 : ((orderedEdges code1529) == edges1529) = true := Eq.refl true

private theorem adjRaw1529 : ((predecessorsFrom code1529 vertices1529 edges1529).toList == adj1529.toList) = true := Eq.refl true

private theorem adjChecked1529 : (letI := codeOrder code1529; indexedPredecessors code1529.graph) = adj1529 := by
  rw [← predecessorsFrom_eq, verticesChecked1529, beq_iff_eq.mp edgesChecked1529]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1529)

private theorem serial1529 : serialCode code1529 = [16, 290, 311, 560, 562] := Eq.refl [16, 290, 311, 560, 562]

private theorem decoded1529 : decodeKey 4 [16, 290, 311, 560, 562] = some code1529 := by
  rw [← serial1529]
  exact decodeKey_serial code1529 (by decide) (by decide +kernel)

private def code1530 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 7, 1, 1].get⟩

private def adj1530 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 10, 12], [1, 5], [10, 12, 14], [2, 3], [1, 7], [6, 8], [7, 9], [8, 11], [2, 4], [9, 13], [2, 4], [11, 14], [4, 13]]

private def witness1530 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (7, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (6, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 1), (6, 2), (1, 1), (5, 2), (1, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 1), (3, 1), (6, 2), (5, 2)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (3, 2), (6, 2), (6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (2, 1), (6, 2), (2, 1), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (6, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (6, 1), (4, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (2, 1), (6, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (6, 2), (5, 1), (4, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (1, 1), (5, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (4, 1), (2, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (5, 2), (6, 1), (3, 1), (6, 2), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (0, 1), (4, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 2), (4, 1), (0, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 2), (6, 2), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (4, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1530 : Vector Nat 15 := #v[0, 60, 49, 48, 43, 48, 42, 38, 36, 36, 17, 36, 17, 36, 38]

private theorem bfs1530 : bfsCheck 15 (adjData adj1530) (witnessData witness1530) = true := Eq.refl true

private theorem scores1530 : scoresCheck 15 2 (witnessData witness1530) scaled1530.toList = true := Eq.refl true

private theorem margin1530 : marginCheck 15 (adjData adj1530) scaled1530.toList = true := Eq.refl true

private def vertices1530 : Vector code1530.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1530.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1530.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1530.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1530.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1530.extra 2))⟩]

private def edges1530 : List (code1530.Vertex × code1530.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1530.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1530.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1530.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1530.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1530.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1530.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1530.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1530.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1530.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1530.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1530.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1530.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1530.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1530.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1530.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1530.extra 4))⟩, Sum.inl 3)]

private theorem increasing1530 : MostafaCompact.increasing (vertices1530.toList.map (vertexKey code1530)) = true := Eq.refl true

private theorem verticesChecked1530 : (letI := codeOrder code1530; vertexVector code1530.Vertex) = vertices1530 :=
  vertexVector_of_increasing code1530 vertices1530 increasing1530

private theorem edgesChecked1530 : ((orderedEdges code1530) == edges1530) = true := Eq.refl true

private theorem adjRaw1530 : ((predecessorsFrom code1530 vertices1530 edges1530).toList == adj1530.toList) = true := Eq.refl true

private theorem adjChecked1530 : (letI := codeOrder code1530; indexedPredecessors code1530.graph) = adj1530 := by
  rw [← predecessorsFrom_eq, verticesChecked1530, beq_iff_eq.mp edgesChecked1530]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1530)

private theorem serial1530 : serialCode code1530 = [16, 290, 311, 561, 561] := Eq.refl [16, 290, 311, 561, 561]

private theorem decoded1530 : decodeKey 4 [16, 290, 311, 561, 561] = some code1530 := by
  rw [← serial1530]
  exact decodeKey_serial code1530 (by decide) (by decide +kernel)

private def code1531 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 0, 5].get⟩

private def adj1531 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [4, 6, 10], [1, 5], [2, 9, 14], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1531 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (3, 1), (6, 1), (3, 1), (5, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (6, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1531 : Vector Nat 15 := #v[0, 38, 70, 28, 70, 36, 44, 28, 36, 44, 30, 14, 6, 14, 30]

private theorem bfs1531 : bfsCheck 15 (adjData adj1531) (witnessData witness1531) = true := Eq.refl true

private theorem scores1531 : scoresCheck 15 2 (witnessData witness1531) scaled1531.toList = true := Eq.refl true

private theorem margin1531 : marginCheck 15 (adjData adj1531) scaled1531.toList = true := Eq.refl true

private def vertices1531 : Vector code1531.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1531.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1531.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1531.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1531.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1531.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1531.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1531.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1531.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1531.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1531.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1531.extra 4))⟩]

private def edges1531 : List (code1531.Vertex × code1531.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1531.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1531.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1531.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1531.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1531.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1531.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1531.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1531.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1531.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1531.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1531.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1531.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1531.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1531.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1531.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1531.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1531.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1531.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1531.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1531.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1531.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1531.extra 4))⟩, Sum.inl 3)]

private theorem increasing1531 : MostafaCompact.increasing (vertices1531.toList.map (vertexKey code1531)) = true := Eq.refl true

private theorem verticesChecked1531 : (letI := codeOrder code1531; vertexVector code1531.Vertex) = vertices1531 :=
  vertexVector_of_increasing code1531 vertices1531 increasing1531

private theorem edgesChecked1531 : ((orderedEdges code1531) == edges1531) = true := Eq.refl true

private theorem adjRaw1531 : ((predecessorsFrom code1531 vertices1531 edges1531).toList == adj1531.toList) = true := Eq.refl true

private theorem adjChecked1531 : (letI := codeOrder code1531; indexedPredecessors code1531.graph) = adj1531 := by
  rw [← predecessorsFrom_eq, verticesChecked1531, beq_iff_eq.mp edgesChecked1531]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1531)

private theorem serial1531 : serialCode code1531 = [16, 291, 307, 560, 565] := Eq.refl [16, 291, 307, 560, 565]

private theorem decoded1531 : decodeKey 4 [16, 291, 307, 560, 565] = some code1531 := by
  rw [← serial1531]
  exact decodeKey_serial code1531 (by decide) (by decide +kernel)

private def code1532 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 1, 4].get⟩

private def adj1532 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [6, 10, 11], [1, 5], [9, 10, 14], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 4], [2, 12], [11, 13], [12, 14], [4, 13]]

private def witness1532 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(5, 1), (4, 1), (2, 1), (5, 2), (0, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (5, 2), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (6, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (6, 2), (1, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1532 : Vector Nat 15 := #v[0, 44, 60, 32, 60, 37, 43, 32, 37, 43, 30, 22, 12, 12, 22]

private theorem bfs1532 : bfsCheck 15 (adjData adj1532) (witnessData witness1532) = true := Eq.refl true

private theorem scores1532 : scoresCheck 15 2 (witnessData witness1532) scaled1532.toList = true := Eq.refl true

private theorem margin1532 : marginCheck 15 (adjData adj1532) scaled1532.toList = true := Eq.refl true

private def vertices1532 : Vector code1532.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1532.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1532.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1532.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1532.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1532.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1532.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1532.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1532.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1532.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1532.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1532.extra 4))⟩]

private def edges1532 : List (code1532.Vertex × code1532.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1532.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1532.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1532.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1532.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1532.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1532.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1532.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1532.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1532.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1532.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1532.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1532.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1532.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1532.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1532.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1532.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1532.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1532.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1532.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1532.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1532.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1532.extra 4))⟩, Sum.inl 3)]

private theorem increasing1532 : MostafaCompact.increasing (vertices1532.toList.map (vertexKey code1532)) = true := Eq.refl true

private theorem verticesChecked1532 : (letI := codeOrder code1532; vertexVector code1532.Vertex) = vertices1532 :=
  vertexVector_of_increasing code1532 vertices1532 increasing1532

private theorem edgesChecked1532 : ((orderedEdges code1532) == edges1532) = true := Eq.refl true

private theorem adjRaw1532 : ((predecessorsFrom code1532 vertices1532 edges1532).toList == adj1532.toList) = true := Eq.refl true

private theorem adjChecked1532 : (letI := codeOrder code1532; indexedPredecessors code1532.graph) = adj1532 := by
  rw [← predecessorsFrom_eq, verticesChecked1532, beq_iff_eq.mp edgesChecked1532]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1532)

private theorem serial1532 : serialCode code1532 = [16, 291, 307, 561, 564] := Eq.refl [16, 291, 307, 561, 564]

private theorem decoded1532 : decodeKey 4 [16, 291, 307, 561, 564] = some code1532 := by
  rw [← serial1532]
  exact decodeKey_serial code1532 (by decide) (by decide +kernel)

private def code1533 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 3, 2, 3].get⟩

private def adj1533 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [6, 10, 12], [1, 5], [9, 11, 14], [3, 6], [2, 5], [1, 8], [7, 9], [4, 8], [2, 11], [4, 10], [2, 13], [12, 14], [4, 13]]

private def witness1533 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 1), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (0, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (4, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (2, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (6, 2), (1, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1533 : Vector Nat 15 := #v[0, 48, 52, 35, 52, 38, 42, 35, 38, 42, 22, 22, 19, 16, 19]

private theorem bfs1533 : bfsCheck 15 (adjData adj1533) (witnessData witness1533) = true := Eq.refl true

private theorem scores1533 : scoresCheck 15 2 (witnessData witness1533) scaled1533.toList = true := Eq.refl true

private theorem margin1533 : marginCheck 15 (adjData adj1533) scaled1533.toList = true := Eq.refl true

private def vertices1533 : Vector code1533.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1533.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1533.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1533.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1533.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1533.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1533.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1533.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1533.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1533.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1533.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1533.extra 4))⟩]

private def edges1533 : List (code1533.Vertex × code1533.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1533.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1533.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1533.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1533.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1533.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1533.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1533.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1533.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1533.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1533.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1533.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1533.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1533.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1533.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1533.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1533.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1533.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1533.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1533.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1533.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1533.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1533.extra 4))⟩, Sum.inl 3)]

private theorem increasing1533 : MostafaCompact.increasing (vertices1533.toList.map (vertexKey code1533)) = true := Eq.refl true

private theorem verticesChecked1533 : (letI := codeOrder code1533; vertexVector code1533.Vertex) = vertices1533 :=
  vertexVector_of_increasing code1533 vertices1533 increasing1533

private theorem edgesChecked1533 : ((orderedEdges code1533) == edges1533) = true := Eq.refl true

private theorem adjRaw1533 : ((predecessorsFrom code1533 vertices1533 edges1533).toList == adj1533.toList) = true := Eq.refl true

private theorem adjChecked1533 : (letI := codeOrder code1533; indexedPredecessors code1533.graph) = adj1533 := by
  rw [← predecessorsFrom_eq, verticesChecked1533, beq_iff_eq.mp edgesChecked1533]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1533)

private theorem serial1533 : serialCode code1533 = [16, 291, 307, 562, 563] := Eq.refl [16, 291, 307, 562, 563]

private theorem decoded1533 : decodeKey 4 [16, 291, 307, 562, 563] = some code1533 := by
  rw [← serial1533]
  exact decodeKey_serial code1533 (by decide) (by decide +kernel)

private def code1534 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 4, 0, 4].get⟩

private def adj1534 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [4, 6, 11], [1, 5], [2, 10, 14], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [4, 9], [2, 12], [11, 13], [12, 14], [4, 13]]

private def witness1534 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 2), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 2), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 2), (5, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (5, 2), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 3), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (5, 2), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 1), (2, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (4, 1), (3, 1), (7, 3), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 3), (7, 3), (3, 2), (6, 2), (2, 1), (5, 2), (4, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (2, 1), (5, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1534 : Vector Nat 15 := #v[0, 131, 210, 112, 198, 130, 148, 79, 92, 110, 128, 68, 25, 23, 64]

private theorem bfs1534 : bfsCheck 15 (adjData adj1534) (witnessData witness1534) = true := Eq.refl true

private theorem scores1534 : scoresCheck 15 6 (witnessData witness1534) scaled1534.toList = true := Eq.refl true

private theorem margin1534 : marginCheck 15 (adjData adj1534) scaled1534.toList = true := Eq.refl true

private def vertices1534 : Vector code1534.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1534.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1534.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1534.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1534.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1534.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1534.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1534.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1534.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1534.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1534.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1534.extra 4))⟩]

private def edges1534 : List (code1534.Vertex × code1534.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1534.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1534.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1534.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1534.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1534.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1534.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1534.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1534.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1534.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1534.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1534.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1534.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1534.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1534.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1534.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1534.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1534.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1534.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1534.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1534.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1534.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1534.extra 4))⟩, Sum.inl 3)]

private theorem increasing1534 : MostafaCompact.increasing (vertices1534.toList.map (vertexKey code1534)) = true := Eq.refl true

private theorem verticesChecked1534 : (letI := codeOrder code1534; vertexVector code1534.Vertex) = vertices1534 :=
  vertexVector_of_increasing code1534 vertices1534 increasing1534

private theorem edgesChecked1534 : ((orderedEdges code1534) == edges1534) = true := Eq.refl true

private theorem adjRaw1534 : ((predecessorsFrom code1534 vertices1534 edges1534).toList == adj1534.toList) = true := Eq.refl true

private theorem adjChecked1534 : (letI := codeOrder code1534; indexedPredecessors code1534.graph) = adj1534 := by
  rw [← predecessorsFrom_eq, verticesChecked1534, beq_iff_eq.mp edgesChecked1534]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1534)

private theorem serial1534 : serialCode code1534 = [16, 291, 308, 560, 564] := Eq.refl [16, 291, 308, 560, 564]

private theorem decoded1534 : decodeKey 4 [16, 291, 308, 560, 564] = some code1534 := by
  rw [← serial1534]
  exact decodeKey_serial code1534 (by decide) (by decide +kernel)

private def code1535 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 3, 4, 1, 3].get⟩

private def adj1535 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 7], [6, 11, 12], [1, 5], [10, 11, 14], [3, 6], [2, 5], [1, 8], [7, 9], [8, 10], [4, 9], [2, 4], [2, 13], [12, 14], [4, 13]]

private def witness1535 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (2, 1), (5, 1), (0, 1), (4, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (3, 1), (2, 1), (6, 1), (6, 2), (5, 2), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (4, 1), (3, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 2), (6, 2), (1, 1), (5, 2), (4, 2), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1535 : Vector Nat 15 := #v[0, 48, 57, 38, 53, 42, 46, 32, 34, 38, 42, 28, 17, 10, 15]

private theorem bfs1535 : bfsCheck 15 (adjData adj1535) (witnessData witness1535) = true := Eq.refl true

private theorem scores1535 : scoresCheck 15 2 (witnessData witness1535) scaled1535.toList = true := Eq.refl true

private theorem margin1535 : marginCheck 15 (adjData adj1535) scaled1535.toList = true := Eq.refl true

private def vertices1535 : Vector code1535.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1535.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1535.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1535.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1535.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1535.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1535.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1535.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1535.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1535.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1535.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1535.extra 4))⟩]

private def edges1535 : List (code1535.Vertex × code1535.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1535.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1535.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1535.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1535.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1535.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code1535.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1535.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1535.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1535.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1535.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1535.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1535.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1535.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1535.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1535.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1535.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1535.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1535.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1535.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1535.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1535.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1535.extra 4))⟩, Sum.inl 3)]

private theorem increasing1535 : MostafaCompact.increasing (vertices1535.toList.map (vertexKey code1535)) = true := Eq.refl true

private theorem verticesChecked1535 : (letI := codeOrder code1535; vertexVector code1535.Vertex) = vertices1535 :=
  vertexVector_of_increasing code1535 vertices1535 increasing1535

private theorem edgesChecked1535 : ((orderedEdges code1535) == edges1535) = true := Eq.refl true

private theorem adjRaw1535 : ((predecessorsFrom code1535 vertices1535 edges1535).toList == adj1535.toList) = true := Eq.refl true

private theorem adjChecked1535 : (letI := codeOrder code1535; indexedPredecessors code1535.graph) = adj1535 := by
  rw [← predecessorsFrom_eq, verticesChecked1535, beq_iff_eq.mp edgesChecked1535]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1535)

private theorem serial1535 : serialCode code1535 = [16, 291, 308, 561, 563] := Eq.refl [16, 291, 308, 561, 563]

private theorem decoded1535 : decodeKey 4 [16, 291, 308, 561, 563] = some code1535 := by
  rw [← serial1535]
  exact decodeKey_serial code1535 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1524).take 12 = [[16, 290, 309, 560, 564], [16, 290, 309, 561, 563], [16, 290, 309, 562, 562], [16, 290, 310, 560, 563], [16, 290, 310, 561, 562], [16, 290, 311, 560, 562], [16, 290, 311, 561, 561], [16, 291, 307, 560, 565], [16, 291, 307, 561, 564], [16, 291, 307, 562, 563], [16, 291, 308, 560, 564], [16, 291, 308, 561, 563]] :=
  Eq.refl [[16, 290, 309, 560, 564], [16, 290, 309, 561, 563], [16, 290, 309, 562, 562], [16, 290, 310, 560, 563], [16, 290, 310, 561, 562], [16, 290, 311, 560, 562], [16, 290, 311, 561, 561], [16, 291, 307, 560, 565], [16, 291, 307, 561, 564], [16, 291, 307, 562, 563], [16, 291, 308, 560, 564], [16, 291, 308, 561, 563]]

theorem slice1524 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1524 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1524 (MostafaFinal.strict_of_compact code1524 adj1524 witness1524
    scaled1524 6 adjChecked1524.symm bfs1524 scores1524 margin1524)
  (scoresOn_cons decoded1525 (MostafaFinal.strict_of_compact code1525 adj1525 witness1525
    scaled1525 2 adjChecked1525.symm bfs1525 scores1525 margin1525)
  (scoresOn_cons decoded1526 (MostafaFinal.strict_of_compact code1526 adj1526 witness1526
    scaled1526 6 adjChecked1526.symm bfs1526 scores1526 margin1526)
  (scoresOn_cons decoded1527 (MostafaFinal.strict_of_compact code1527 adj1527 witness1527
    scaled1527 2 adjChecked1527.symm bfs1527 scores1527 margin1527)
  (scoresOn_cons decoded1528 (MostafaFinal.strict_of_compact code1528 adj1528 witness1528
    scaled1528 2 adjChecked1528.symm bfs1528 scores1528 margin1528)
  (scoresOn_cons decoded1529 (MostafaFinal.strict_of_compact code1529 adj1529 witness1529
    scaled1529 6 adjChecked1529.symm bfs1529 scores1529 margin1529)
  (scoresOn_cons decoded1530 (MostafaFinal.strict_of_compact code1530 adj1530 witness1530
    scaled1530 2 adjChecked1530.symm bfs1530 scores1530 margin1530)
  (scoresOn_cons decoded1531 (MostafaFinal.strict_of_compact code1531 adj1531 witness1531
    scaled1531 2 adjChecked1531.symm bfs1531 scores1531 margin1531)
  (scoresOn_cons decoded1532 (MostafaFinal.strict_of_compact code1532 adj1532 witness1532
    scaled1532 2 adjChecked1532.symm bfs1532 scores1532 margin1532)
  (scoresOn_cons decoded1533 (MostafaFinal.strict_of_compact code1533 adj1533 witness1533
    scaled1533 2 adjChecked1533.symm bfs1533 scores1533 margin1533)
  (scoresOn_cons decoded1534 (MostafaFinal.strict_of_compact code1534 adj1534 witness1534
    scaled1534 6 adjChecked1534.symm bfs1534 scores1534 margin1534)
  (scoresOn_cons decoded1535 (MostafaFinal.strict_of_compact code1535 adj1535 witness1535
    scaled1535 2 adjChecked1535.symm bfs1535 scores1535 margin1535)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1524N12
