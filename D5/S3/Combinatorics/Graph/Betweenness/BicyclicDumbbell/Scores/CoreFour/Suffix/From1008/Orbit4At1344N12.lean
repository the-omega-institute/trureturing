/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1344N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1344 through 1355. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1344N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1344 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 2, 3].get⟩

private def adj1344 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 11], [2, 4], [8, 10, 13], [2, 8], [6, 7], [4, 10], [6, 9], [4, 12], [11, 13], [6, 12]]

private def witness1344 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1344 : Vector Nat 14 := #v[0, 24, 71, 44, 48, 42, 36, 32, 30, 14, 11, 18, 10, 12]

private theorem bfs1344 : bfsCheck 14 (adjData adj1344) (witnessData witness1344) = true := Eq.refl true

private theorem scores1344 : scoresCheck 14 2 (witnessData witness1344) scaled1344.toList = true := Eq.refl true

private theorem margin1344 : marginCheck 14 (adjData adj1344) scaled1344.toList = true := Eq.refl true

private def vertices1344 : Vector code1344.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1344.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1344.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1344.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1344.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1344.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1344.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1344.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1344.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1344.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1344.extra 4))⟩]

private def edges1344 : List (code1344.Vertex × code1344.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1344.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1344.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1344.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1344.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1344.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1344.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1344.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1344.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1344.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1344.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1344.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1344.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1344.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1344.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1344.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1344.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1344.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1344.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1344.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1344.extra 4))⟩, Sum.inl 3)]

private theorem increasing1344 : MostafaCompact.increasing (vertices1344.toList.map (vertexKey code1344)) = true := Eq.refl true

private theorem verticesChecked1344 : (letI := codeOrder code1344; vertexVector code1344.Vertex) = vertices1344 :=
  vertexVector_of_increasing code1344 vertices1344 increasing1344

private theorem edgesChecked1344 : ((orderedEdges code1344) == edges1344) = true := Eq.refl true

private theorem adjRaw1344 : ((predecessorsFrom code1344 vertices1344 edges1344).toList == adj1344.toList) = true := Eq.refl true

private theorem adjChecked1344 : (letI := codeOrder code1344; indexedPredecessors code1344.graph) = adj1344 := by
  rw [← predecessorsFrom_eq, verticesChecked1344, beq_iff_eq.mp edgesChecked1344]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1344)

private theorem serial1344 : serialCode code1344 = [18, 289, 306, 562, 563] := Eq.refl [18, 289, 306, 562, 563]

private theorem decoded1344 : decodeKey 4 [18, 289, 306, 562, 563] = some code1344 := by
  rw [← serial1344]
  exact decodeKey_serial code1344 (by decide) (by decide +kernel)

private def code1345 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 0, 4].get⟩

private def adj1345 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 10], [2, 4], [4, 9, 13], [2, 8], [7, 9], [6, 8], [4, 11], [10, 12], [11, 13], [6, 12]]

private def witness1345 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 2), (5, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 2), (4, 2), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1345 : Vector Nat 14 := #v[0, 24, 70, 44, 66, 54, 45, 18, 16, 18, 23, 9, 6, 17]

private theorem bfs1345 : bfsCheck 14 (adjData adj1345) (witnessData witness1345) = true := Eq.refl true

private theorem scores1345 : scoresCheck 14 2 (witnessData witness1345) scaled1345.toList = true := Eq.refl true

private theorem margin1345 : marginCheck 14 (adjData adj1345) scaled1345.toList = true := Eq.refl true

private def vertices1345 : Vector code1345.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1345.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1345.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1345.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1345.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1345.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1345.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1345.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1345.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1345.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1345.extra 4))⟩]

private def edges1345 : List (code1345.Vertex × code1345.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1345.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1345.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1345.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1345.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1345.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1345.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1345.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1345.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1345.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1345.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1345.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1345.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1345.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1345.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1345.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1345.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1345.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1345.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1345.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1345.extra 4))⟩, Sum.inl 3)]

private theorem increasing1345 : MostafaCompact.increasing (vertices1345.toList.map (vertexKey code1345)) = true := Eq.refl true

private theorem verticesChecked1345 : (letI := codeOrder code1345; vertexVector code1345.Vertex) = vertices1345 :=
  vertexVector_of_increasing code1345 vertices1345 increasing1345

private theorem edgesChecked1345 : ((orderedEdges code1345) == edges1345) = true := Eq.refl true

private theorem adjRaw1345 : ((predecessorsFrom code1345 vertices1345 edges1345).toList == adj1345.toList) = true := Eq.refl true

private theorem adjChecked1345 : (letI := codeOrder code1345; indexedPredecessors code1345.graph) = adj1345 := by
  rw [← predecessorsFrom_eq, verticesChecked1345, beq_iff_eq.mp edgesChecked1345]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1345)

private theorem serial1345 : serialCode code1345 = [18, 289, 307, 560, 564] := Eq.refl [18, 289, 307, 560, 564]

private theorem decoded1345 : decodeKey 4 [18, 289, 307, 560, 564] = some code1345 := by
  rw [← serial1345]
  exact decodeKey_serial code1345 (by decide) (by decide +kernel)

private def code1346 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 1, 3].get⟩

private def adj1346 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 10, 11], [2, 4], [9, 10, 13], [2, 8], [7, 9], [6, 8], [4, 6], [4, 12], [11, 13], [6, 12]]

private def witness1346 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 1), (6, 1), (6, 1), (7, 1), (8, 3)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 3)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 3), (7, 3), (5, 3), (6, 3), (3, 2), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1346 : Vector Nat 14 := #v[0, 72, 218, 132, 164, 147, 101, 82, 71, 69, 58, 56, 28, 32]

private theorem bfs1346 : bfsCheck 14 (adjData adj1346) (witnessData witness1346) = true := Eq.refl true

private theorem scores1346 : scoresCheck 14 6 (witnessData witness1346) scaled1346.toList = true := Eq.refl true

private theorem margin1346 : marginCheck 14 (adjData adj1346) scaled1346.toList = true := Eq.refl true

private def vertices1346 : Vector code1346.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1346.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1346.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1346.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1346.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1346.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1346.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1346.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1346.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1346.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1346.extra 4))⟩]

private def edges1346 : List (code1346.Vertex × code1346.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1346.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1346.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1346.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1346.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1346.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1346.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1346.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1346.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1346.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1346.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1346.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1346.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1346.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1346.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1346.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1346.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1346.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1346.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1346.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1346.extra 4))⟩, Sum.inl 3)]

private theorem increasing1346 : MostafaCompact.increasing (vertices1346.toList.map (vertexKey code1346)) = true := Eq.refl true

private theorem verticesChecked1346 : (letI := codeOrder code1346; vertexVector code1346.Vertex) = vertices1346 :=
  vertexVector_of_increasing code1346 vertices1346 increasing1346

private theorem edgesChecked1346 : ((orderedEdges code1346) == edges1346) = true := Eq.refl true

private theorem adjRaw1346 : ((predecessorsFrom code1346 vertices1346 edges1346).toList == adj1346.toList) = true := Eq.refl true

private theorem adjChecked1346 : (letI := codeOrder code1346; indexedPredecessors code1346.graph) = adj1346 := by
  rw [← predecessorsFrom_eq, verticesChecked1346, beq_iff_eq.mp edgesChecked1346]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1346)

private theorem serial1346 : serialCode code1346 = [18, 289, 307, 561, 563] := Eq.refl [18, 289, 307, 561, 563]

private theorem decoded1346 : decodeKey 4 [18, 289, 307, 561, 563] = some code1346 := by
  rw [← serial1346]
  exact decodeKey_serial code1346 (by decide) (by decide +kernel)

private def code1347 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 2, 2].get⟩

private def adj1347 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 10, 12], [2, 4], [9, 11, 13], [2, 8], [7, 9], [6, 8], [4, 11], [6, 10], [4, 13], [6, 12]]

private def witness1347 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (4, 2), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 2), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (4, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1347 : Vector Nat 14 := #v[0, 24, 74, 44, 50, 48, 26, 30, 26, 24, 16, 10, 16, 10]

private theorem bfs1347 : bfsCheck 14 (adjData adj1347) (witnessData witness1347) = true := Eq.refl true

private theorem scores1347 : scoresCheck 14 2 (witnessData witness1347) scaled1347.toList = true := Eq.refl true

private theorem margin1347 : marginCheck 14 (adjData adj1347) scaled1347.toList = true := Eq.refl true

private def vertices1347 : Vector code1347.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1347.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1347.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1347.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1347.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1347.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1347.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1347.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1347.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1347.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1347.extra 4))⟩]

private def edges1347 : List (code1347.Vertex × code1347.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1347.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1347.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1347.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1347.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1347.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1347.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1347.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1347.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1347.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1347.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1347.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1347.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1347.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1347.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1347.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1347.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1347.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1347.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1347.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1347.extra 4))⟩, Sum.inl 3)]

private theorem increasing1347 : MostafaCompact.increasing (vertices1347.toList.map (vertexKey code1347)) = true := Eq.refl true

private theorem verticesChecked1347 : (letI := codeOrder code1347; vertexVector code1347.Vertex) = vertices1347 :=
  vertexVector_of_increasing code1347 vertices1347 increasing1347

private theorem edgesChecked1347 : ((orderedEdges code1347) == edges1347) = true := Eq.refl true

private theorem adjRaw1347 : ((predecessorsFrom code1347 vertices1347 edges1347).toList == adj1347.toList) = true := Eq.refl true

private theorem adjChecked1347 : (letI := codeOrder code1347; indexedPredecessors code1347.graph) = adj1347 := by
  rw [← predecessorsFrom_eq, verticesChecked1347, beq_iff_eq.mp edgesChecked1347]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1347)

private theorem serial1347 : serialCode code1347 = [18, 289, 307, 562, 562] := Eq.refl [18, 289, 307, 562, 562]

private theorem decoded1347 : decodeKey 4 [18, 289, 307, 562, 562] = some code1347 := by
  rw [← serial1347]
  exact decodeKey_serial code1347 (by decide) (by decide +kernel)

private def code1348 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 4, 0, 3].get⟩

private def adj1348 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 11], [2, 4], [4, 10, 13], [2, 8], [7, 9], [8, 10], [6, 9], [4, 12], [11, 13], [6, 12]]

private def witness1348 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1348 : Vector Nat 14 := #v[0, 24, 75, 44, 61, 54, 43, 25, 19, 18, 21, 14, 2, 8]

private theorem bfs1348 : bfsCheck 14 (adjData adj1348) (witnessData witness1348) = true := Eq.refl true

private theorem scores1348 : scoresCheck 14 2 (witnessData witness1348) scaled1348.toList = true := Eq.refl true

private theorem margin1348 : marginCheck 14 (adjData adj1348) scaled1348.toList = true := Eq.refl true

private def vertices1348 : Vector code1348.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1348.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1348.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1348.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1348.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1348.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1348.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1348.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1348.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1348.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1348.extra 4))⟩]

private def edges1348 : List (code1348.Vertex × code1348.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1348.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1348.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1348.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1348.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1348.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1348.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1348.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1348.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1348.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1348.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1348.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1348.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1348.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1348.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1348.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1348.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1348.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1348.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1348.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1348.extra 4))⟩, Sum.inl 3)]

private theorem increasing1348 : MostafaCompact.increasing (vertices1348.toList.map (vertexKey code1348)) = true := Eq.refl true

private theorem verticesChecked1348 : (letI := codeOrder code1348; vertexVector code1348.Vertex) = vertices1348 :=
  vertexVector_of_increasing code1348 vertices1348 increasing1348

private theorem edgesChecked1348 : ((orderedEdges code1348) == edges1348) = true := Eq.refl true

private theorem adjRaw1348 : ((predecessorsFrom code1348 vertices1348 edges1348).toList == adj1348.toList) = true := Eq.refl true

private theorem adjChecked1348 : (letI := codeOrder code1348; indexedPredecessors code1348.graph) = adj1348 := by
  rw [← predecessorsFrom_eq, verticesChecked1348, beq_iff_eq.mp edgesChecked1348]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1348)

private theorem serial1348 : serialCode code1348 = [18, 289, 308, 560, 563] := Eq.refl [18, 289, 308, 560, 563]

private theorem decoded1348 : decodeKey 4 [18, 289, 308, 560, 563] = some code1348 := by
  rw [← serial1348]
  exact decodeKey_serial code1348 (by decide) (by decide +kernel)

private def code1349 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 4, 1, 2].get⟩

private def adj1349 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 11, 12], [2, 4], [10, 11, 13], [2, 8], [7, 9], [8, 10], [6, 9], [4, 6], [4, 13], [6, 12]]

private def witness1349 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (7, 1), (6, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1349 : Vector Nat 14 := #v[0, 24, 76, 44, 50, 50, 26, 31, 25, 22, 20, 18, 13, 7]

private theorem bfs1349 : bfsCheck 14 (adjData adj1349) (witnessData witness1349) = true := Eq.refl true

private theorem scores1349 : scoresCheck 14 2 (witnessData witness1349) scaled1349.toList = true := Eq.refl true

private theorem margin1349 : marginCheck 14 (adjData adj1349) scaled1349.toList = true := Eq.refl true

private def vertices1349 : Vector code1349.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1349.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1349.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1349.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1349.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1349.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1349.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1349.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1349.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1349.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1349.extra 4))⟩]

private def edges1349 : List (code1349.Vertex × code1349.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1349.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1349.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1349.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1349.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1349.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1349.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1349.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1349.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1349.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1349.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1349.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1349.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1349.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1349.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1349.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1349.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1349.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1349.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1349.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1349.extra 4))⟩, Sum.inl 3)]

private theorem increasing1349 : MostafaCompact.increasing (vertices1349.toList.map (vertexKey code1349)) = true := Eq.refl true

private theorem verticesChecked1349 : (letI := codeOrder code1349; vertexVector code1349.Vertex) = vertices1349 :=
  vertexVector_of_increasing code1349 vertices1349 increasing1349

private theorem edgesChecked1349 : ((orderedEdges code1349) == edges1349) = true := Eq.refl true

private theorem adjRaw1349 : ((predecessorsFrom code1349 vertices1349 edges1349).toList == adj1349.toList) = true := Eq.refl true

private theorem adjChecked1349 : (letI := codeOrder code1349; indexedPredecessors code1349.graph) = adj1349 := by
  rw [← predecessorsFrom_eq, verticesChecked1349, beq_iff_eq.mp edgesChecked1349]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1349)

private theorem serial1349 : serialCode code1349 = [18, 289, 308, 561, 562] := Eq.refl [18, 289, 308, 561, 562]

private theorem decoded1349 : decodeKey 4 [18, 289, 308, 561, 562] = some code1349 := by
  rw [← serial1349]
  exact decodeKey_serial code1349 (by decide) (by decide +kernel)

private def code1350 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 5, 0, 2].get⟩

private def adj1350 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 12], [2, 4], [4, 11, 13], [2, 8], [7, 9], [8, 10], [9, 11], [6, 10], [4, 13], [6, 12]]

private def witness1350 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (1, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1350 : Vector Nat 14 := #v[0, 24, 78, 44, 54, 52, 39, 32, 24, 20, 18, 22, 7, 4]

private theorem bfs1350 : bfsCheck 14 (adjData adj1350) (witnessData witness1350) = true := Eq.refl true

private theorem scores1350 : scoresCheck 14 2 (witnessData witness1350) scaled1350.toList = true := Eq.refl true

private theorem margin1350 : marginCheck 14 (adjData adj1350) scaled1350.toList = true := Eq.refl true

private def vertices1350 : Vector code1350.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1350.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1350.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1350.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1350.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1350.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1350.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1350.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1350.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1350.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1350.extra 4))⟩]

private def edges1350 : List (code1350.Vertex × code1350.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1350.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1350.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1350.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1350.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1350.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1350.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1350.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1350.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1350.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1350.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1350.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1350.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1350.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1350.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1350.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1350.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1350.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1350.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1350.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1350.extra 4))⟩, Sum.inl 3)]

private theorem increasing1350 : MostafaCompact.increasing (vertices1350.toList.map (vertexKey code1350)) = true := Eq.refl true

private theorem verticesChecked1350 : (letI := codeOrder code1350; vertexVector code1350.Vertex) = vertices1350 :=
  vertexVector_of_increasing code1350 vertices1350 increasing1350

private theorem edgesChecked1350 : ((orderedEdges code1350) == edges1350) = true := Eq.refl true

private theorem adjRaw1350 : ((predecessorsFrom code1350 vertices1350 edges1350).toList == adj1350.toList) = true := Eq.refl true

private theorem adjChecked1350 : (letI := codeOrder code1350; indexedPredecessors code1350.graph) = adj1350 := by
  rw [← predecessorsFrom_eq, verticesChecked1350, beq_iff_eq.mp edgesChecked1350]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1350)

private theorem serial1350 : serialCode code1350 = [18, 289, 309, 560, 562] := Eq.refl [18, 289, 309, 560, 562]

private theorem decoded1350 : decodeKey 4 [18, 289, 309, 560, 562] = some code1350 := by
  rw [← serial1350]
  exact decodeKey_serial code1350 (by decide) (by decide +kernel)

private def code1351 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 5, 1, 1].get⟩

private def adj1351 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 11, 13], [2, 4], [11, 12, 13], [2, 8], [7, 9], [8, 10], [9, 12], [4, 6], [6, 10], [4, 6]]

private def witness1351 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 1), (7, 1), (6, 1), (8, 3), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (7, 3), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 3), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 3), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 3), (4, 2), (1, 1), (3, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 3), (2, 1), (4, 2), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (0, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (5, 3), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (3, 1), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 2), (5, 3), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2)], #v[(8, 3), (7, 3), (5, 3), (6, 3), (3, 2), (4, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 2), (2, 1), (0, 1)]]

private def scaled1351 : Vector Nat 14 := #v[0, 72, 236, 132, 141, 148, 87, 108, 86, 72, 62, 41, 64, 41]

private theorem bfs1351 : bfsCheck 14 (adjData adj1351) (witnessData witness1351) = true := Eq.refl true

private theorem scores1351 : scoresCheck 14 6 (witnessData witness1351) scaled1351.toList = true := Eq.refl true

private theorem margin1351 : marginCheck 14 (adjData adj1351) scaled1351.toList = true := Eq.refl true

private def vertices1351 : Vector code1351.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1351.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1351.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1351.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1351.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1351.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1351.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1351.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1351.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1351.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1351.extra 4))⟩]

private def edges1351 : List (code1351.Vertex × code1351.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1351.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1351.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1351.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1351.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1351.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1351.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1351.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1351.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1351.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1351.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1351.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1351.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1351.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1351.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1351.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1351.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1351.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1351.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1351.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1351.extra 4))⟩, Sum.inl 3)]

private theorem increasing1351 : MostafaCompact.increasing (vertices1351.toList.map (vertexKey code1351)) = true := Eq.refl true

private theorem verticesChecked1351 : (letI := codeOrder code1351; vertexVector code1351.Vertex) = vertices1351 :=
  vertexVector_of_increasing code1351 vertices1351 increasing1351

private theorem edgesChecked1351 : ((orderedEdges code1351) == edges1351) = true := Eq.refl true

private theorem adjRaw1351 : ((predecessorsFrom code1351 vertices1351 edges1351).toList == adj1351.toList) = true := Eq.refl true

private theorem adjChecked1351 : (letI := codeOrder code1351; indexedPredecessors code1351.graph) = adj1351 := by
  rw [← predecessorsFrom_eq, verticesChecked1351, beq_iff_eq.mp edgesChecked1351]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1351)

private theorem serial1351 : serialCode code1351 = [18, 289, 309, 561, 561] := Eq.refl [18, 289, 309, 561, 561]

private theorem decoded1351 : decodeKey 4 [18, 289, 309, 561, 561] = some code1351 := by
  rw [← serial1351]
  exact decodeKey_serial code1351 (by decide) (by decide +kernel)

private def code1352 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 0, 4].get⟩

private def adj1352 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 10], [2, 7], [4, 9, 13], [4, 5], [2, 9], [6, 8], [4, 11], [10, 12], [11, 13], [6, 12]]

private def witness1352 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (3, 2), (3, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 2), (5, 2), (2, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1352 : Vector Nat 14 := #v[0, 24, 66, 44, 48, 34, 48, 36, 34, 36, 20, 6, 6, 20]

private theorem bfs1352 : bfsCheck 14 (adjData adj1352) (witnessData witness1352) = true := Eq.refl true

private theorem scores1352 : scoresCheck 14 2 (witnessData witness1352) scaled1352.toList = true := Eq.refl true

private theorem margin1352 : marginCheck 14 (adjData adj1352) scaled1352.toList = true := Eq.refl true

private def vertices1352 : Vector code1352.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1352.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1352.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1352.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1352.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1352.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1352.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1352.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1352.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1352.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1352.extra 4))⟩]

private def edges1352 : List (code1352.Vertex × code1352.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1352.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1352.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1352.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1352.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1352.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1352.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1352.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1352.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1352.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1352.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1352.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1352.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1352.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1352.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1352.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1352.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1352.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1352.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1352.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1352.extra 4))⟩, Sum.inl 3)]

private theorem increasing1352 : MostafaCompact.increasing (vertices1352.toList.map (vertexKey code1352)) = true := Eq.refl true

private theorem verticesChecked1352 : (letI := codeOrder code1352; vertexVector code1352.Vertex) = vertices1352 :=
  vertexVector_of_increasing code1352 vertices1352 increasing1352

private theorem edgesChecked1352 : ((orderedEdges code1352) == edges1352) = true := Eq.refl true

private theorem adjRaw1352 : ((predecessorsFrom code1352 vertices1352 edges1352).toList == adj1352.toList) = true := Eq.refl true

private theorem adjChecked1352 : (letI := codeOrder code1352; indexedPredecessors code1352.graph) = adj1352 := by
  rw [← predecessorsFrom_eq, verticesChecked1352, beq_iff_eq.mp edgesChecked1352]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1352)

private theorem serial1352 : serialCode code1352 = [18, 290, 306, 560, 564] := Eq.refl [18, 290, 306, 560, 564]

private theorem decoded1352 : decodeKey 4 [18, 290, 306, 560, 564] = some code1352 := by
  rw [← serial1352]
  exact decodeKey_serial code1352 (by decide) (by decide +kernel)

private def code1353 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 1, 3].get⟩

private def adj1353 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 10, 11], [2, 7], [9, 10, 13], [4, 5], [2, 9], [6, 8], [4, 6], [4, 12], [11, 13], [6, 12]]

private def witness1353 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 2), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 2), (5, 3), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1353 : Vector Nat 14 := #v[0, 72, 211, 132, 125, 110, 125, 108, 110, 108, 43, 41, 22, 41]

private theorem bfs1353 : bfsCheck 14 (adjData adj1353) (witnessData witness1353) = true := Eq.refl true

private theorem scores1353 : scoresCheck 14 6 (witnessData witness1353) scaled1353.toList = true := Eq.refl true

private theorem margin1353 : marginCheck 14 (adjData adj1353) scaled1353.toList = true := Eq.refl true

private def vertices1353 : Vector code1353.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1353.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1353.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1353.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1353.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1353.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1353.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1353.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1353.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1353.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1353.extra 4))⟩]

private def edges1353 : List (code1353.Vertex × code1353.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1353.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1353.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1353.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1353.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1353.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1353.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1353.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1353.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1353.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1353.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1353.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1353.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1353.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1353.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1353.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1353.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1353.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1353.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1353.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1353.extra 4))⟩, Sum.inl 3)]

private theorem increasing1353 : MostafaCompact.increasing (vertices1353.toList.map (vertexKey code1353)) = true := Eq.refl true

private theorem verticesChecked1353 : (letI := codeOrder code1353; vertexVector code1353.Vertex) = vertices1353 :=
  vertexVector_of_increasing code1353 vertices1353 increasing1353

private theorem edgesChecked1353 : ((orderedEdges code1353) == edges1353) = true := Eq.refl true

private theorem adjRaw1353 : ((predecessorsFrom code1353 vertices1353 edges1353).toList == adj1353.toList) = true := Eq.refl true

private theorem adjChecked1353 : (letI := codeOrder code1353; indexedPredecessors code1353.graph) = adj1353 := by
  rw [← predecessorsFrom_eq, verticesChecked1353, beq_iff_eq.mp edgesChecked1353]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1353)

private theorem serial1353 : serialCode code1353 = [18, 290, 306, 561, 563] := Eq.refl [18, 290, 306, 561, 563]

private theorem decoded1353 : decodeKey 4 [18, 290, 306, 561, 563] = some code1353 := by
  rw [← serial1353]
  exact decodeKey_serial code1353 (by decide) (by decide +kernel)

private def code1354 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 2, 2].get⟩

private def adj1354 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [7, 10, 12], [2, 7], [9, 11, 13], [4, 5], [2, 9], [6, 8], [4, 11], [6, 10], [4, 13], [6, 12]]

private def witness1354 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 1), (7, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (6, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (3, 2), (1, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (4, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (4, 2), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1354 : Vector Nat 14 := #v[0, 24, 72, 44, 38, 38, 38, 36, 38, 36, 10, 10, 10, 10]

private theorem bfs1354 : bfsCheck 14 (adjData adj1354) (witnessData witness1354) = true := Eq.refl true

private theorem scores1354 : scoresCheck 14 2 (witnessData witness1354) scaled1354.toList = true := Eq.refl true

private theorem margin1354 : marginCheck 14 (adjData adj1354) scaled1354.toList = true := Eq.refl true

private def vertices1354 : Vector code1354.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1354.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1354.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1354.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1354.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1354.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1354.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1354.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1354.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1354.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1354.extra 4))⟩]

private def edges1354 : List (code1354.Vertex × code1354.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1354.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1354.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1354.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1354.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1354.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1354.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1354.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1354.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1354.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1354.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1354.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1354.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1354.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1354.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1354.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1354.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1354.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1354.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1354.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1354.extra 4))⟩, Sum.inl 3)]

private theorem increasing1354 : MostafaCompact.increasing (vertices1354.toList.map (vertexKey code1354)) = true := Eq.refl true

private theorem verticesChecked1354 : (letI := codeOrder code1354; vertexVector code1354.Vertex) = vertices1354 :=
  vertexVector_of_increasing code1354 vertices1354 increasing1354

private theorem edgesChecked1354 : ((orderedEdges code1354) == edges1354) = true := Eq.refl true

private theorem adjRaw1354 : ((predecessorsFrom code1354 vertices1354 edges1354).toList == adj1354.toList) = true := Eq.refl true

private theorem adjChecked1354 : (letI := codeOrder code1354; indexedPredecessors code1354.graph) = adj1354 := by
  rw [← predecessorsFrom_eq, verticesChecked1354, beq_iff_eq.mp edgesChecked1354]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1354)

private theorem serial1354 : serialCode code1354 = [18, 290, 306, 562, 562] := Eq.refl [18, 290, 306, 562, 562]

private theorem decoded1354 : decodeKey 4 [18, 290, 306, 562, 562] = some code1354 := by
  rw [← serial1354]
  exact decodeKey_serial code1354 (by decide) (by decide +kernel)

private def code1355 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 3, 0, 3].get⟩

private def adj1355 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 11], [2, 7], [4, 10, 13], [4, 5], [2, 9], [8, 10], [6, 9], [4, 12], [11, 13], [6, 12]]

private def witness1355 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (7, 2), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1355 : Vector Nat 14 := #v[0, 24, 70, 44, 52, 45, 40, 45, 28, 27, 27, 14, 2, 8]

private theorem bfs1355 : bfsCheck 14 (adjData adj1355) (witnessData witness1355) = true := Eq.refl true

private theorem scores1355 : scoresCheck 14 2 (witnessData witness1355) scaled1355.toList = true := Eq.refl true

private theorem margin1355 : marginCheck 14 (adjData adj1355) scaled1355.toList = true := Eq.refl true

private def vertices1355 : Vector code1355.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1355.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1355.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1355.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1355.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1355.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1355.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1355.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1355.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1355.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1355.extra 4))⟩]

private def edges1355 : List (code1355.Vertex × code1355.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1355.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1355.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1355.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1355.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1355.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1355.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1355.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1355.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1355.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1355.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1355.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1355.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1355.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1355.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1355.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1355.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1355.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1355.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1355.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1355.extra 4))⟩, Sum.inl 3)]

private theorem increasing1355 : MostafaCompact.increasing (vertices1355.toList.map (vertexKey code1355)) = true := Eq.refl true

private theorem verticesChecked1355 : (letI := codeOrder code1355; vertexVector code1355.Vertex) = vertices1355 :=
  vertexVector_of_increasing code1355 vertices1355 increasing1355

private theorem edgesChecked1355 : ((orderedEdges code1355) == edges1355) = true := Eq.refl true

private theorem adjRaw1355 : ((predecessorsFrom code1355 vertices1355 edges1355).toList == adj1355.toList) = true := Eq.refl true

private theorem adjChecked1355 : (letI := codeOrder code1355; indexedPredecessors code1355.graph) = adj1355 := by
  rw [← predecessorsFrom_eq, verticesChecked1355, beq_iff_eq.mp edgesChecked1355]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1355)

private theorem serial1355 : serialCode code1355 = [18, 290, 307, 560, 563] := Eq.refl [18, 290, 307, 560, 563]

private theorem decoded1355 : decodeKey 4 [18, 290, 307, 560, 563] = some code1355 := by
  rw [← serial1355]
  exact decodeKey_serial code1355 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1344).take 12 = [[18, 289, 306, 562, 563], [18, 289, 307, 560, 564], [18, 289, 307, 561, 563], [18, 289, 307, 562, 562], [18, 289, 308, 560, 563], [18, 289, 308, 561, 562], [18, 289, 309, 560, 562], [18, 289, 309, 561, 561], [18, 290, 306, 560, 564], [18, 290, 306, 561, 563], [18, 290, 306, 562, 562], [18, 290, 307, 560, 563]] :=
  Eq.refl [[18, 289, 306, 562, 563], [18, 289, 307, 560, 564], [18, 289, 307, 561, 563], [18, 289, 307, 562, 562], [18, 289, 308, 560, 563], [18, 289, 308, 561, 562], [18, 289, 309, 560, 562], [18, 289, 309, 561, 561], [18, 290, 306, 560, 564], [18, 290, 306, 561, 563], [18, 290, 306, 562, 562], [18, 290, 307, 560, 563]]

theorem slice1344 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1344 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1344 (MostafaFinal.strict_of_compact code1344 adj1344 witness1344
    scaled1344 2 adjChecked1344.symm bfs1344 scores1344 margin1344)
  (scoresOn_cons decoded1345 (MostafaFinal.strict_of_compact code1345 adj1345 witness1345
    scaled1345 2 adjChecked1345.symm bfs1345 scores1345 margin1345)
  (scoresOn_cons decoded1346 (MostafaFinal.strict_of_compact code1346 adj1346 witness1346
    scaled1346 6 adjChecked1346.symm bfs1346 scores1346 margin1346)
  (scoresOn_cons decoded1347 (MostafaFinal.strict_of_compact code1347 adj1347 witness1347
    scaled1347 2 adjChecked1347.symm bfs1347 scores1347 margin1347)
  (scoresOn_cons decoded1348 (MostafaFinal.strict_of_compact code1348 adj1348 witness1348
    scaled1348 2 adjChecked1348.symm bfs1348 scores1348 margin1348)
  (scoresOn_cons decoded1349 (MostafaFinal.strict_of_compact code1349 adj1349 witness1349
    scaled1349 2 adjChecked1349.symm bfs1349 scores1349 margin1349)
  (scoresOn_cons decoded1350 (MostafaFinal.strict_of_compact code1350 adj1350 witness1350
    scaled1350 2 adjChecked1350.symm bfs1350 scores1350 margin1350)
  (scoresOn_cons decoded1351 (MostafaFinal.strict_of_compact code1351 adj1351 witness1351
    scaled1351 6 adjChecked1351.symm bfs1351 scores1351 margin1351)
  (scoresOn_cons decoded1352 (MostafaFinal.strict_of_compact code1352 adj1352 witness1352
    scaled1352 2 adjChecked1352.symm bfs1352 scores1352 margin1352)
  (scoresOn_cons decoded1353 (MostafaFinal.strict_of_compact code1353 adj1353 witness1353
    scaled1353 6 adjChecked1353.symm bfs1353 scores1353 margin1353)
  (scoresOn_cons decoded1354 (MostafaFinal.strict_of_compact code1354 adj1354 witness1354
    scaled1354 2 adjChecked1354.symm bfs1354 scores1354 margin1354)
  (scoresOn_cons decoded1355 (MostafaFinal.strict_of_compact code1355 adj1355 witness1355
    scaled1355 2 adjChecked1355.symm bfs1355 scores1355 margin1355)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1344N12
