/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1416/Orbit4At1512N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1512 through 1523. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1512N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1512 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 1, 8, 1, 1].get⟩

private def adj1512 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 9, 11], [1, 2], [9, 11, 14], [1, 6], [5, 7], [6, 8], [7, 10], [2, 4], [8, 12], [2, 4], [10, 13], [12, 14], [4, 13]]

private def witness1512 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (6, 1), (4, 1), (7, 1), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (5, 1), (3, 1), (6, 1), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (6, 1), (1, 1), (6, 2), (1, 1), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (2, 1), (6, 1), (2, 1), (6, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (5, 2), (6, 2), (6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (2, 1), (6, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (6, 1), (5, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (1, 1), (6, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (0, 1), (5, 1), (2, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (6, 2), (6, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (2, 2), (5, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 2), (6, 2), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (6, 2), (6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1512 : Vector Nat 15 := #v[0, 62, 51, 50, 45, 44, 40, 36, 34, 18, 34, 18, 34, 36, 40]

private theorem bfs1512 : bfsCheck 15 (adjData adj1512) (witnessData witness1512) = true := Eq.refl true

private theorem scores1512 : scoresCheck 15 2 (witnessData witness1512) scaled1512.toList = true := Eq.refl true

private theorem margin1512 : marginCheck 15 (adjData adj1512) scaled1512.toList = true := Eq.refl true

private def vertices1512 : Vector code1512.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1512.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1512.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1512.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1512.extra 2))⟩]

private def edges1512 : List (code1512.Vertex × code1512.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1512.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1512.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1512.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1512.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1512.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1512.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1512.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1512.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1512.extra 2))⟩), (Sum.inr ⟨2, (⟨6, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1512.extra 2))⟩), (Sum.inr ⟨2, (⟨7, by decide⟩ : Fin (code1512.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1512.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1512.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1512.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1512.extra 4))⟩, Sum.inl 3)]

private theorem increasing1512 : MostafaCompact.increasing (vertices1512.toList.map (vertexKey code1512)) = true := Eq.refl true

private theorem verticesChecked1512 : (letI := codeOrder code1512; vertexVector code1512.Vertex) = vertices1512 :=
  vertexVector_of_increasing code1512 vertices1512 increasing1512

private theorem edgesChecked1512 : ((orderedEdges code1512) == edges1512) = true := Eq.refl true

private theorem adjRaw1512 : ((predecessorsFrom code1512 vertices1512 edges1512).toList == adj1512.toList) = true := Eq.refl true

private theorem adjChecked1512 : (letI := codeOrder code1512; indexedPredecessors code1512.graph) = adj1512 := by
  rw [← predecessorsFrom_eq, verticesChecked1512, beq_iff_eq.mp edgesChecked1512]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1512)

private theorem serial1512 : serialCode code1512 = [16, 289, 312, 561, 561] := Eq.refl [16, 289, 312, 561, 561]

private theorem decoded1512 : decodeKey 4 [16, 289, 312, 561, 561] = some code1512 := by
  rw [← serial1512]
  exact decodeKey_serial code1512 (by decide) (by decide +kernel)

private def code1513 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 0, 7].get⟩

private def adj1513 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 7, 14], [2, 3], [1, 7], [4, 6], [2, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1513 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (4, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (6, 1), (3, 1), (5, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1513 : Vector Nat 15 := #v[0, 32, 72, 24, 72, 36, 24, 36, 42, 30, 18, 12, 18, 30, 42]

private theorem bfs1513 : bfsCheck 15 (adjData adj1513) (witnessData witness1513) = true := Eq.refl true

private theorem scores1513 : scoresCheck 15 2 (witnessData witness1513) scaled1513.toList = true := Eq.refl true

private theorem margin1513 : marginCheck 15 (adjData adj1513) scaled1513.toList = true := Eq.refl true

private def vertices1513 : Vector code1513.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1513.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1513.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1513.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1513.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1513.extra 4))⟩]

private def edges1513 : List (code1513.Vertex × code1513.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1513.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1513.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1513.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1513.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1513.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1513.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1513.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1513.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1513.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1513.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1513.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1513.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1513.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1513.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1513.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1513.extra 4))⟩, Sum.inl 3)]

private theorem increasing1513 : MostafaCompact.increasing (vertices1513.toList.map (vertexKey code1513)) = true := Eq.refl true

private theorem verticesChecked1513 : (letI := codeOrder code1513; vertexVector code1513.Vertex) = vertices1513 :=
  vertexVector_of_increasing code1513 vertices1513 increasing1513

private theorem edgesChecked1513 : ((orderedEdges code1513) == edges1513) = true := Eq.refl true

private theorem adjRaw1513 : ((predecessorsFrom code1513 vertices1513 edges1513).toList == adj1513.toList) = true := Eq.refl true

private theorem adjChecked1513 : (letI := codeOrder code1513; indexedPredecessors code1513.graph) = adj1513 := by
  rw [← predecessorsFrom_eq, verticesChecked1513, beq_iff_eq.mp edgesChecked1513]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1513)

private theorem serial1513 : serialCode code1513 = [16, 290, 306, 560, 567] := Eq.refl [16, 290, 306, 560, 567]

private theorem decoded1513 : decodeKey 4 [16, 290, 306, 560, 567] = some code1513 := by
  rw [← serial1513]
  exact decodeKey_serial code1513 (by decide) (by decide +kernel)

private def code1514 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 1, 6].get⟩

private def adj1514 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [7, 8, 14], [2, 3], [1, 7], [4, 6], [2, 4], [2, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1514 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (5, 2), (6, 2), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (6, 1), (3, 1), (5, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 2), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1514 : Vector Nat 15 := #v[0, 39, 64, 28, 64, 36, 28, 36, 31, 36, 24, 16, 16, 24, 36]

private theorem bfs1514 : bfsCheck 15 (adjData adj1514) (witnessData witness1514) = true := Eq.refl true

private theorem scores1514 : scoresCheck 15 2 (witnessData witness1514) scaled1514.toList = true := Eq.refl true

private theorem margin1514 : marginCheck 15 (adjData adj1514) scaled1514.toList = true := Eq.refl true

private def vertices1514 : Vector code1514.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1514.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1514.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1514.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1514.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1514.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1514.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1514.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1514.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1514.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1514.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1514.extra 4))⟩]

private def edges1514 : List (code1514.Vertex × code1514.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1514.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1514.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1514.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1514.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1514.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1514.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1514.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1514.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1514.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1514.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1514.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1514.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1514.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1514.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1514.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1514.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1514.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1514.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1514.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1514.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1514.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1514.extra 4))⟩, Sum.inl 3)]

private theorem increasing1514 : MostafaCompact.increasing (vertices1514.toList.map (vertexKey code1514)) = true := Eq.refl true

private theorem verticesChecked1514 : (letI := codeOrder code1514; vertexVector code1514.Vertex) = vertices1514 :=
  vertexVector_of_increasing code1514 vertices1514 increasing1514

private theorem edgesChecked1514 : ((orderedEdges code1514) == edges1514) = true := Eq.refl true

private theorem adjRaw1514 : ((predecessorsFrom code1514 vertices1514 edges1514).toList == adj1514.toList) = true := Eq.refl true

private theorem adjChecked1514 : (letI := codeOrder code1514; indexedPredecessors code1514.graph) = adj1514 := by
  rw [← predecessorsFrom_eq, verticesChecked1514, beq_iff_eq.mp edgesChecked1514]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1514)

private theorem serial1514 : serialCode code1514 = [16, 290, 306, 561, 566] := Eq.refl [16, 290, 306, 561, 566]

private theorem decoded1514 : decodeKey 4 [16, 290, 306, 561, 566] = some code1514 := by
  rw [← serial1514]
  exact decodeKey_serial code1514 (by decide) (by decide +kernel)

private def code1515 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 2, 5].get⟩

private def adj1515 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 8, 10], [1, 5], [7, 9, 14], [2, 3], [1, 7], [4, 6], [2, 9], [4, 8], [2, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1515 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (6, 2), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (6, 2), (2, 1), (5, 1), (4, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1515 : Vector Nat 15 := #v[0, 44, 58, 31, 58, 36, 31, 36, 24, 24, 30, 21, 18, 21, 30]

private theorem bfs1515 : bfsCheck 15 (adjData adj1515) (witnessData witness1515) = true := Eq.refl true

private theorem scores1515 : scoresCheck 15 2 (witnessData witness1515) scaled1515.toList = true := Eq.refl true

private theorem margin1515 : marginCheck 15 (adjData adj1515) scaled1515.toList = true := Eq.refl true

private def vertices1515 : Vector code1515.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1515.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1515.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1515.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1515.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1515.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1515.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1515.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1515.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1515.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1515.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1515.extra 4))⟩]

private def edges1515 : List (code1515.Vertex × code1515.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1515.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1515.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1515.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1515.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1515.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1515.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1515.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1515.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1515.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1515.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1515.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1515.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1515.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1515.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1515.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1515.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1515.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1515.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1515.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1515.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1515.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1515.extra 4))⟩, Sum.inl 3)]

private theorem increasing1515 : MostafaCompact.increasing (vertices1515.toList.map (vertexKey code1515)) = true := Eq.refl true

private theorem verticesChecked1515 : (letI := codeOrder code1515; vertexVector code1515.Vertex) = vertices1515 :=
  vertexVector_of_increasing code1515 vertices1515 increasing1515

private theorem edgesChecked1515 : ((orderedEdges code1515) == edges1515) = true := Eq.refl true

private theorem adjRaw1515 : ((predecessorsFrom code1515 vertices1515 edges1515).toList == adj1515.toList) = true := Eq.refl true

private theorem adjChecked1515 : (letI := codeOrder code1515; indexedPredecessors code1515.graph) = adj1515 := by
  rw [← predecessorsFrom_eq, verticesChecked1515, beq_iff_eq.mp edgesChecked1515]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1515)

private theorem serial1515 : serialCode code1515 = [16, 290, 306, 562, 565] := Eq.refl [16, 290, 306, 562, 565]

private theorem decoded1515 : decodeKey 4 [16, 290, 306, 562, 565] = some code1515 := by
  rw [← serial1515]
  exact decodeKey_serial code1515 (by decide) (by decide +kernel)

private def code1516 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 2, 3, 4].get⟩

private def adj1516 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 8, 11], [1, 5], [7, 10, 14], [2, 3], [1, 7], [4, 6], [2, 9], [8, 10], [4, 9], [2, 12], [11, 13], [12, 14], [4, 13]]

private def witness1516 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (4, 1), (1, 1), (4, 1), (5, 2), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (0, 1), (5, 2), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 2), (0, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (5, 2), (4, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (1, 1), (4, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (2, 1), (5, 1), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1516 : Vector Nat 15 := #v[0, 46, 55, 33, 55, 37, 33, 37, 23, 20, 23, 26, 20, 20, 26]

private theorem bfs1516 : bfsCheck 15 (adjData adj1516) (witnessData witness1516) = true := Eq.refl true

private theorem scores1516 : scoresCheck 15 2 (witnessData witness1516) scaled1516.toList = true := Eq.refl true

private theorem margin1516 : marginCheck 15 (adjData adj1516) scaled1516.toList = true := Eq.refl true

private def vertices1516 : Vector code1516.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1516.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1516.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1516.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1516.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1516.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1516.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1516.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1516.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1516.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1516.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1516.extra 4))⟩]

private def edges1516 : List (code1516.Vertex × code1516.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1516.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1516.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1516.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1516.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1516.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1516.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1516.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1516.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1516.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1516.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1516.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1516.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1516.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1516.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1516.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1516.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1516.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1516.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1516.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1516.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1516.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1516.extra 4))⟩, Sum.inl 3)]

private theorem increasing1516 : MostafaCompact.increasing (vertices1516.toList.map (vertexKey code1516)) = true := Eq.refl true

private theorem verticesChecked1516 : (letI := codeOrder code1516; vertexVector code1516.Vertex) = vertices1516 :=
  vertexVector_of_increasing code1516 vertices1516 increasing1516

private theorem edgesChecked1516 : ((orderedEdges code1516) == edges1516) = true := Eq.refl true

private theorem adjRaw1516 : ((predecessorsFrom code1516 vertices1516 edges1516).toList == adj1516.toList) = true := Eq.refl true

private theorem adjChecked1516 : (letI := codeOrder code1516; indexedPredecessors code1516.graph) = adj1516 := by
  rw [← predecessorsFrom_eq, verticesChecked1516, beq_iff_eq.mp edgesChecked1516]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1516)

private theorem serial1516 : serialCode code1516 = [16, 290, 306, 563, 564] := Eq.refl [16, 290, 306, 563, 564]

private theorem decoded1516 : decodeKey 4 [16, 290, 306, 563, 564] = some code1516 := by
  rw [← serial1516]
  exact decodeKey_serial code1516 (by decide) (by decide +kernel)

private def code1517 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 0, 6].get⟩

private def adj1517 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 8, 14], [2, 3], [1, 7], [6, 8], [4, 7], [2, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1517 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2), (5, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 3), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 2), (4, 1), (7, 3), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 3), (7, 3), (4, 2), (6, 2), (3, 1), (5, 2), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1517 : Vector Nat 15 := #v[0, 113, 231, 106, 216, 136, 58, 80, 110, 113, 71, 37, 35, 67, 109]

private theorem bfs1517 : bfsCheck 15 (adjData adj1517) (witnessData witness1517) = true := Eq.refl true

private theorem scores1517 : scoresCheck 15 6 (witnessData witness1517) scaled1517.toList = true := Eq.refl true

private theorem margin1517 : marginCheck 15 (adjData adj1517) scaled1517.toList = true := Eq.refl true

private def vertices1517 : Vector code1517.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1517.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1517.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1517.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1517.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1517.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1517.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1517.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1517.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1517.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1517.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1517.extra 4))⟩]

private def edges1517 : List (code1517.Vertex × code1517.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1517.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1517.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1517.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1517.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1517.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1517.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1517.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1517.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1517.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1517.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1517.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1517.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1517.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1517.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1517.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1517.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1517.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1517.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1517.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1517.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1517.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1517.extra 4))⟩, Sum.inl 3)]

private theorem increasing1517 : MostafaCompact.increasing (vertices1517.toList.map (vertexKey code1517)) = true := Eq.refl true

private theorem verticesChecked1517 : (letI := codeOrder code1517; vertexVector code1517.Vertex) = vertices1517 :=
  vertexVector_of_increasing code1517 vertices1517 increasing1517

private theorem edgesChecked1517 : ((orderedEdges code1517) == edges1517) = true := Eq.refl true

private theorem adjRaw1517 : ((predecessorsFrom code1517 vertices1517 edges1517).toList == adj1517.toList) = true := Eq.refl true

private theorem adjChecked1517 : (letI := codeOrder code1517; indexedPredecessors code1517.graph) = adj1517 := by
  rw [← predecessorsFrom_eq, verticesChecked1517, beq_iff_eq.mp edgesChecked1517]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1517)

private theorem serial1517 : serialCode code1517 = [16, 290, 307, 560, 566] := Eq.refl [16, 290, 307, 560, 566]

private theorem decoded1517 : decodeKey 4 [16, 290, 307, 560, 566] = some code1517 := by
  rw [← serial1517]
  exact decodeKey_serial code1517 (by decide) (by decide +kernel)

private def code1518 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 1, 5].get⟩

private def adj1518 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 9, 10], [1, 5], [8, 9, 14], [2, 3], [1, 7], [6, 8], [4, 7], [2, 4], [2, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1518 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (4, 2), (3, 1), (6, 1), (6, 2), (5, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (5, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 2), (6, 2), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1518 : Vector Nat 15 := #v[0, 42, 65, 34, 61, 42, 26, 30, 38, 31, 31, 19, 13, 17, 29]

private theorem bfs1518 : bfsCheck 15 (adjData adj1518) (witnessData witness1518) = true := Eq.refl true

private theorem scores1518 : scoresCheck 15 2 (witnessData witness1518) scaled1518.toList = true := Eq.refl true

private theorem margin1518 : marginCheck 15 (adjData adj1518) scaled1518.toList = true := Eq.refl true

private def vertices1518 : Vector code1518.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1518.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1518.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1518.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1518.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1518.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1518.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1518.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1518.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1518.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1518.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1518.extra 4))⟩]

private def edges1518 : List (code1518.Vertex × code1518.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1518.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1518.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1518.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1518.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1518.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1518.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1518.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1518.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1518.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1518.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1518.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1518.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1518.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1518.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1518.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1518.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1518.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1518.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1518.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1518.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1518.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1518.extra 4))⟩, Sum.inl 3)]

private theorem increasing1518 : MostafaCompact.increasing (vertices1518.toList.map (vertexKey code1518)) = true := Eq.refl true

private theorem verticesChecked1518 : (letI := codeOrder code1518; vertexVector code1518.Vertex) = vertices1518 :=
  vertexVector_of_increasing code1518 vertices1518 increasing1518

private theorem edgesChecked1518 : ((orderedEdges code1518) == edges1518) = true := Eq.refl true

private theorem adjRaw1518 : ((predecessorsFrom code1518 vertices1518 edges1518).toList == adj1518.toList) = true := Eq.refl true

private theorem adjChecked1518 : (letI := codeOrder code1518; indexedPredecessors code1518.graph) = adj1518 := by
  rw [← predecessorsFrom_eq, verticesChecked1518, beq_iff_eq.mp edgesChecked1518]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1518)

private theorem serial1518 : serialCode code1518 = [16, 290, 307, 561, 565] := Eq.refl [16, 290, 307, 561, 565]

private theorem decoded1518 : decodeKey 4 [16, 290, 307, 561, 565] = some code1518 := by
  rw [← serial1518]
  exact decodeKey_serial code1518 (by decide) (by decide +kernel)

private def code1519 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 2, 4].get⟩

private def adj1519 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 9, 11], [1, 5], [8, 10, 14], [2, 3], [1, 7], [6, 8], [4, 7], [2, 10], [4, 9], [2, 12], [11, 13], [12, 14], [4, 13]]

private def witness1519 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (6, 3), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (1, 1), (5, 2), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (4, 2), (2, 1), (5, 1), (6, 3), (5, 2), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (2, 1), (4, 1), (5, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 2), (6, 3), (1, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1519 : Vector Nat 15 := #v[0, 139, 176, 110, 164, 126, 91, 98, 114, 76, 73, 77, 55, 52, 71]

private theorem bfs1519 : bfsCheck 15 (adjData adj1519) (witnessData witness1519) = true := Eq.refl true

private theorem scores1519 : scoresCheck 15 6 (witnessData witness1519) scaled1519.toList = true := Eq.refl true

private theorem margin1519 : marginCheck 15 (adjData adj1519) scaled1519.toList = true := Eq.refl true

private def vertices1519 : Vector code1519.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1519.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1519.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1519.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1519.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1519.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1519.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1519.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1519.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1519.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1519.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1519.extra 4))⟩]

private def edges1519 : List (code1519.Vertex × code1519.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1519.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1519.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1519.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1519.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1519.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1519.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1519.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1519.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1519.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1519.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1519.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1519.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1519.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1519.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1519.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1519.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1519.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1519.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1519.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1519.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1519.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1519.extra 4))⟩, Sum.inl 3)]

private theorem increasing1519 : MostafaCompact.increasing (vertices1519.toList.map (vertexKey code1519)) = true := Eq.refl true

private theorem verticesChecked1519 : (letI := codeOrder code1519; vertexVector code1519.Vertex) = vertices1519 :=
  vertexVector_of_increasing code1519 vertices1519 increasing1519

private theorem edgesChecked1519 : ((orderedEdges code1519) == edges1519) = true := Eq.refl true

private theorem adjRaw1519 : ((predecessorsFrom code1519 vertices1519 edges1519).toList == adj1519.toList) = true := Eq.refl true

private theorem adjChecked1519 : (letI := codeOrder code1519; indexedPredecessors code1519.graph) = adj1519 := by
  rw [← predecessorsFrom_eq, verticesChecked1519, beq_iff_eq.mp edgesChecked1519]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1519)

private theorem serial1519 : serialCode code1519 = [16, 290, 307, 562, 564] := Eq.refl [16, 290, 307, 562, 564]

private theorem decoded1519 : decodeKey 4 [16, 290, 307, 562, 564] = some code1519 := by
  rw [← serial1519]
  exact decodeKey_serial code1519 (by decide) (by decide +kernel)

private def code1520 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 3, 3, 3].get⟩

private def adj1520 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 9, 12], [1, 5], [8, 11, 14], [2, 3], [1, 7], [6, 8], [4, 7], [2, 10], [9, 11], [4, 10], [2, 13], [12, 14], [4, 13]]

private def witness1520 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (4, 2), (1, 1), (4, 1), (5, 1), (5, 2), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1)], #v[(5, 1), (4, 1), (4, 2), (5, 1), (0, 1), (5, 2), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (5, 2), (0, 1), (3, 1), (4, 1), (5, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (5, 2), (4, 1), (1, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1520 : Vector Nat 15 := #v[0, 48, 55, 38, 51, 42, 32, 34, 38, 23, 19, 21, 23, 19, 21]

private theorem bfs1520 : bfsCheck 15 (adjData adj1520) (witnessData witness1520) = true := Eq.refl true

private theorem scores1520 : scoresCheck 15 2 (witnessData witness1520) scaled1520.toList = true := Eq.refl true

private theorem margin1520 : marginCheck 15 (adjData adj1520) scaled1520.toList = true := Eq.refl true

private def vertices1520 : Vector code1520.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1520.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1520.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1520.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1520.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1520.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1520.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1520.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1520.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1520.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1520.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1520.extra 4))⟩]

private def edges1520 : List (code1520.Vertex × code1520.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1520.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1520.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1520.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1520.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1520.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1520.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1520.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1520.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1520.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1520.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1520.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1520.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1520.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1520.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1520.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1520.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1520.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1520.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1520.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1520.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1520.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1520.extra 4))⟩, Sum.inl 3)]

private theorem increasing1520 : MostafaCompact.increasing (vertices1520.toList.map (vertexKey code1520)) = true := Eq.refl true

private theorem verticesChecked1520 : (letI := codeOrder code1520; vertexVector code1520.Vertex) = vertices1520 :=
  vertexVector_of_increasing code1520 vertices1520 increasing1520

private theorem edgesChecked1520 : ((orderedEdges code1520) == edges1520) = true := Eq.refl true

private theorem adjRaw1520 : ((predecessorsFrom code1520 vertices1520 edges1520).toList == adj1520.toList) = true := Eq.refl true

private theorem adjChecked1520 : (letI := codeOrder code1520; indexedPredecessors code1520.graph) = adj1520 := by
  rw [← predecessorsFrom_eq, verticesChecked1520, beq_iff_eq.mp edgesChecked1520]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1520)

private theorem serial1520 : serialCode code1520 = [16, 290, 307, 563, 563] := Eq.refl [16, 290, 307, 563, 563]

private theorem decoded1520 : decodeKey 4 [16, 290, 307, 563, 563] = some code1520 := by
  rw [← serial1520]
  exact decodeKey_serial code1520 (by decide) (by decide +kernel)

private def code1521 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 0, 5].get⟩

private def adj1521 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [4, 5, 10], [1, 5], [2, 9, 14], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 11], [10, 12], [11, 13], [12, 14], [4, 13]]

private def witness1521 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 1), (4, 1), (7, 2), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1521 : Vector Nat 15 := #v[0, 43, 77, 43, 69, 51, 18, 21, 29, 37, 31, 15, 6, 13, 29]

private theorem bfs1521 : bfsCheck 15 (adjData adj1521) (witnessData witness1521) = true := Eq.refl true

private theorem scores1521 : scoresCheck 15 2 (witnessData witness1521) scaled1521.toList = true := Eq.refl true

private theorem margin1521 : marginCheck 15 (adjData adj1521) scaled1521.toList = true := Eq.refl true

private def vertices1521 : Vector code1521.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1521.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1521.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1521.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1521.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1521.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1521.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1521.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1521.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1521.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1521.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1521.extra 4))⟩]

private def edges1521 : List (code1521.Vertex × code1521.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1521.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1521.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1521.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1521.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1521.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1521.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1521.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1521.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1521.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1521.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1521.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1521.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1521.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1521.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1521.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1521.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1521.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1521.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1521.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1521.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1521.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1521.extra 4))⟩, Sum.inl 3)]

private theorem increasing1521 : MostafaCompact.increasing (vertices1521.toList.map (vertexKey code1521)) = true := Eq.refl true

private theorem verticesChecked1521 : (letI := codeOrder code1521; vertexVector code1521.Vertex) = vertices1521 :=
  vertexVector_of_increasing code1521 vertices1521 increasing1521

private theorem edgesChecked1521 : ((orderedEdges code1521) == edges1521) = true := Eq.refl true

private theorem adjRaw1521 : ((predecessorsFrom code1521 vertices1521 edges1521).toList == adj1521.toList) = true := Eq.refl true

private theorem adjChecked1521 : (letI := codeOrder code1521; indexedPredecessors code1521.graph) = adj1521 := by
  rw [← predecessorsFrom_eq, verticesChecked1521, beq_iff_eq.mp edgesChecked1521]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1521)

private theorem serial1521 : serialCode code1521 = [16, 290, 308, 560, 565] := Eq.refl [16, 290, 308, 560, 565]

private theorem decoded1521 : decodeKey 4 [16, 290, 308, 560, 565] = some code1521 := by
  rw [← serial1521]
  exact decodeKey_serial code1521 (by decide) (by decide +kernel)

private def code1522 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 1, 4].get⟩

private def adj1522 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 10, 11], [1, 5], [9, 10, 14], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 4], [2, 12], [11, 13], [12, 14], [4, 13]]

private def witness1522 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (5, 2), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (4, 1), (4, 1), (2, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (5, 2), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1522 : Vector Nat 15 := #v[0, 47, 65, 42, 57, 48, 26, 27, 32, 38, 32, 24, 14, 12, 20]

private theorem bfs1522 : bfsCheck 15 (adjData adj1522) (witnessData witness1522) = true := Eq.refl true

private theorem scores1522 : scoresCheck 15 2 (witnessData witness1522) scaled1522.toList = true := Eq.refl true

private theorem margin1522 : marginCheck 15 (adjData adj1522) scaled1522.toList = true := Eq.refl true

private def vertices1522 : Vector code1522.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1522.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1522.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1522.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1522.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1522.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1522.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1522.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1522.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1522.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1522.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1522.extra 4))⟩]

private def edges1522 : List (code1522.Vertex × code1522.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1522.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1522.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1522.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1522.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1522.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1522.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1522.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1522.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1522.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1522.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1522.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1522.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1522.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1522.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1522.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1522.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1522.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1522.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1522.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1522.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1522.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1522.extra 4))⟩, Sum.inl 3)]

private theorem increasing1522 : MostafaCompact.increasing (vertices1522.toList.map (vertexKey code1522)) = true := Eq.refl true

private theorem verticesChecked1522 : (letI := codeOrder code1522; vertexVector code1522.Vertex) = vertices1522 :=
  vertexVector_of_increasing code1522 vertices1522 increasing1522

private theorem edgesChecked1522 : ((orderedEdges code1522) == edges1522) = true := Eq.refl true

private theorem adjRaw1522 : ((predecessorsFrom code1522 vertices1522 edges1522).toList == adj1522.toList) = true := Eq.refl true

private theorem adjChecked1522 : (letI := codeOrder code1522; indexedPredecessors code1522.graph) = adj1522 := by
  rw [← predecessorsFrom_eq, verticesChecked1522, beq_iff_eq.mp edgesChecked1522]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1522)

private theorem serial1522 : serialCode code1522 = [16, 290, 308, 561, 564] := Eq.refl [16, 290, 308, 561, 564]

private theorem decoded1522 : decodeKey 4 [16, 290, 308, 561, 564] = some code1522 := by
  rw [← serial1522]
  exact decodeKey_serial code1522 (by decide) (by decide +kernel)

private def code1523 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 2, 4, 2, 3].get⟩

private def adj1523 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 6], [5, 10, 12], [1, 5], [9, 11, 14], [2, 3], [1, 7], [6, 8], [7, 9], [4, 8], [2, 11], [4, 10], [2, 13], [12, 14], [4, 13]]

private def witness1523 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (5, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (4, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (5, 1), (4, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1523 : Vector Nat 15 := #v[0, 50, 56, 42, 48, 46, 31, 31, 34, 38, 24, 22, 21, 17, 18]

private theorem bfs1523 : bfsCheck 15 (adjData adj1523) (witnessData witness1523) = true := Eq.refl true

private theorem scores1523 : scoresCheck 15 2 (witnessData witness1523) scaled1523.toList = true := Eq.refl true

private theorem margin1523 : marginCheck 15 (adjData adj1523) scaled1523.toList = true := Eq.refl true

private def vertices1523 : Vector code1523.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1523.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1523.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1523.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1523.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1523.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1523.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1523.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1523.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1523.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1523.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1523.extra 4))⟩]

private def edges1523 : List (code1523.Vertex × code1523.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1523.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1523.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1523.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code1523.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1523.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1523.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1523.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1523.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1523.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1523.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1523.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1523.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1523.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1523.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1523.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1523.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1523.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1523.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1523.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1523.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1523.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1523.extra 4))⟩, Sum.inl 3)]

private theorem increasing1523 : MostafaCompact.increasing (vertices1523.toList.map (vertexKey code1523)) = true := Eq.refl true

private theorem verticesChecked1523 : (letI := codeOrder code1523; vertexVector code1523.Vertex) = vertices1523 :=
  vertexVector_of_increasing code1523 vertices1523 increasing1523

private theorem edgesChecked1523 : ((orderedEdges code1523) == edges1523) = true := Eq.refl true

private theorem adjRaw1523 : ((predecessorsFrom code1523 vertices1523 edges1523).toList == adj1523.toList) = true := Eq.refl true

private theorem adjChecked1523 : (letI := codeOrder code1523; indexedPredecessors code1523.graph) = adj1523 := by
  rw [← predecessorsFrom_eq, verticesChecked1523, beq_iff_eq.mp edgesChecked1523]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1523)

private theorem serial1523 : serialCode code1523 = [16, 290, 308, 562, 563] := Eq.refl [16, 290, 308, 562, 563]

private theorem decoded1523 : decodeKey 4 [16, 290, 308, 562, 563] = some code1523 := by
  rw [← serial1523]
  exact decodeKey_serial code1523 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1512).take 12 = [[16, 289, 312, 561, 561], [16, 290, 306, 560, 567], [16, 290, 306, 561, 566], [16, 290, 306, 562, 565], [16, 290, 306, 563, 564], [16, 290, 307, 560, 566], [16, 290, 307, 561, 565], [16, 290, 307, 562, 564], [16, 290, 307, 563, 563], [16, 290, 308, 560, 565], [16, 290, 308, 561, 564], [16, 290, 308, 562, 563]] :=
  Eq.refl [[16, 289, 312, 561, 561], [16, 290, 306, 560, 567], [16, 290, 306, 561, 566], [16, 290, 306, 562, 565], [16, 290, 306, 563, 564], [16, 290, 307, 560, 566], [16, 290, 307, 561, 565], [16, 290, 307, 562, 564], [16, 290, 307, 563, 563], [16, 290, 308, 560, 565], [16, 290, 308, 561, 564], [16, 290, 308, 562, 563]]

theorem slice1512 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1512 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1512 (MostafaFinal.strict_of_compact code1512 adj1512 witness1512
    scaled1512 2 adjChecked1512.symm bfs1512 scores1512 margin1512)
  (scoresOn_cons decoded1513 (MostafaFinal.strict_of_compact code1513 adj1513 witness1513
    scaled1513 2 adjChecked1513.symm bfs1513 scores1513 margin1513)
  (scoresOn_cons decoded1514 (MostafaFinal.strict_of_compact code1514 adj1514 witness1514
    scaled1514 2 adjChecked1514.symm bfs1514 scores1514 margin1514)
  (scoresOn_cons decoded1515 (MostafaFinal.strict_of_compact code1515 adj1515 witness1515
    scaled1515 2 adjChecked1515.symm bfs1515 scores1515 margin1515)
  (scoresOn_cons decoded1516 (MostafaFinal.strict_of_compact code1516 adj1516 witness1516
    scaled1516 2 adjChecked1516.symm bfs1516 scores1516 margin1516)
  (scoresOn_cons decoded1517 (MostafaFinal.strict_of_compact code1517 adj1517 witness1517
    scaled1517 6 adjChecked1517.symm bfs1517 scores1517 margin1517)
  (scoresOn_cons decoded1518 (MostafaFinal.strict_of_compact code1518 adj1518 witness1518
    scaled1518 2 adjChecked1518.symm bfs1518 scores1518 margin1518)
  (scoresOn_cons decoded1519 (MostafaFinal.strict_of_compact code1519 adj1519 witness1519
    scaled1519 6 adjChecked1519.symm bfs1519 scores1519 margin1519)
  (scoresOn_cons decoded1520 (MostafaFinal.strict_of_compact code1520 adj1520 witness1520
    scaled1520 2 adjChecked1520.symm bfs1520 scores1520 margin1520)
  (scoresOn_cons decoded1521 (MostafaFinal.strict_of_compact code1521 adj1521 witness1521
    scaled1521 2 adjChecked1521.symm bfs1521 scores1521 margin1521)
  (scoresOn_cons decoded1522 (MostafaFinal.strict_of_compact code1522 adj1522 witness1522
    scaled1522 2 adjChecked1522.symm bfs1522 scores1522 margin1522)
  (scoresOn_cons decoded1523 (MostafaFinal.strict_of_compact code1523 adj1523 witness1523
    scaled1523 2 adjChecked1523.symm bfs1523 scores1523 margin1523)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1512N12
