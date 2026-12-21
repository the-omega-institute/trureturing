/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1332N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1332 through 1343. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1332N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1332 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 1, 3].get⟩

private def adj1332 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 11], [9, 10, 13], [2, 7], [6, 8], [7, 9], [5, 8], [4, 5], [4, 12], [11, 13], [5, 12]]

private def witness1332 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 2), (5, 1), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (4, 1), (4, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (3, 1), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 3), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 3), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1332 : Vector Nat 14 := #v[0, 72, 234, 132, 188, 107, 83, 58, 47, 54, 79, 59, 31, 32]

private theorem bfs1332 : bfsCheck 14 (adjData adj1332) (witnessData witness1332) = true := Eq.refl true

private theorem scores1332 : scoresCheck 14 6 (witnessData witness1332) scaled1332.toList = true := Eq.refl true

private theorem margin1332 : marginCheck 14 (adjData adj1332) scaled1332.toList = true := Eq.refl true

private def vertices1332 : Vector code1332.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1332.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1332.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1332.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1332.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1332.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1332.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1332.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1332.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1332.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1332.extra 4))⟩]

private def edges1332 : List (code1332.Vertex × code1332.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1332.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1332.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1332.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1332.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1332.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1332.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1332.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1332.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1332.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1332.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1332.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1332.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1332.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1332.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1332.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1332.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1332.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1332.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1332.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1332.extra 4))⟩, Sum.inl 3)]

private theorem increasing1332 : MostafaCompact.increasing (vertices1332.toList.map (vertexKey code1332)) = true := Eq.refl true

private theorem verticesChecked1332 : (letI := codeOrder code1332; vertexVector code1332.Vertex) = vertices1332 :=
  vertexVector_of_increasing code1332 vertices1332 increasing1332

private theorem edgesChecked1332 : ((orderedEdges code1332) == edges1332) = true := Eq.refl true

private theorem adjRaw1332 : ((predecessorsFrom code1332 vertices1332 edges1332).toList == adj1332.toList) = true := Eq.refl true

private theorem adjChecked1332 : (letI := codeOrder code1332; indexedPredecessors code1332.graph) = adj1332 := by
  rw [← predecessorsFrom_eq, verticesChecked1332, beq_iff_eq.mp edgesChecked1332]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1332)

private theorem serial1332 : serialCode code1332 = [18, 288, 308, 561, 563] := Eq.refl [18, 288, 308, 561, 563]

private theorem decoded1332 : decodeKey 4 [18, 288, 308, 561, 563] = some code1332 := by
  rw [← serial1332]
  exact decodeKey_serial code1332 (by decide) (by decide +kernel)

private def code1333 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 2, 2].get⟩

private def adj1333 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 12], [9, 11, 13], [2, 7], [6, 8], [7, 9], [5, 8], [4, 11], [5, 10], [4, 13], [5, 12]]

private def witness1333 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1333 : Vector Nat 14 := #v[0, 24, 78, 44, 56, 26, 32, 24, 20, 18, 19, 13, 19, 13]

private theorem bfs1333 : bfsCheck 14 (adjData adj1333) (witnessData witness1333) = true := Eq.refl true

private theorem scores1333 : scoresCheck 14 2 (witnessData witness1333) scaled1333.toList = true := Eq.refl true

private theorem margin1333 : marginCheck 14 (adjData adj1333) scaled1333.toList = true := Eq.refl true

private def vertices1333 : Vector code1333.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1333.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1333.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1333.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1333.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1333.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1333.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1333.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1333.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1333.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1333.extra 4))⟩]

private def edges1333 : List (code1333.Vertex × code1333.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1333.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1333.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1333.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1333.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1333.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1333.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1333.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1333.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1333.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1333.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1333.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1333.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1333.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1333.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1333.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1333.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1333.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1333.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1333.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1333.extra 4))⟩, Sum.inl 3)]

private theorem increasing1333 : MostafaCompact.increasing (vertices1333.toList.map (vertexKey code1333)) = true := Eq.refl true

private theorem verticesChecked1333 : (letI := codeOrder code1333; vertexVector code1333.Vertex) = vertices1333 :=
  vertexVector_of_increasing code1333 vertices1333 increasing1333

private theorem edgesChecked1333 : ((orderedEdges code1333) == edges1333) = true := Eq.refl true

private theorem adjRaw1333 : ((predecessorsFrom code1333 vertices1333 edges1333).toList == adj1333.toList) = true := Eq.refl true

private theorem adjChecked1333 : (letI := codeOrder code1333; indexedPredecessors code1333.graph) = adj1333 := by
  rw [← predecessorsFrom_eq, verticesChecked1333, beq_iff_eq.mp edgesChecked1333]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1333)

private theorem serial1333 : serialCode code1333 = [18, 288, 308, 562, 562] := Eq.refl [18, 288, 308, 562, 562]

private theorem decoded1333 : decodeKey 4 [18, 288, 308, 562, 562] = some code1333 := by
  rw [← serial1333]
  exact decodeKey_serial code1333 (by decide) (by decide +kernel)

private def code1334 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 5, 0, 3].get⟩

private def adj1334 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 11], [4, 10, 13], [2, 7], [6, 8], [7, 9], [8, 10], [5, 9], [4, 12], [11, 13], [5, 12]]

private def witness1334 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1334 : Vector Nat 14 := #v[0, 24, 81, 44, 67, 49, 30, 19, 13, 15, 24, 14, 2, 8]

private theorem bfs1334 : bfsCheck 14 (adjData adj1334) (witnessData witness1334) = true := Eq.refl true

private theorem scores1334 : scoresCheck 14 2 (witnessData witness1334) scaled1334.toList = true := Eq.refl true

private theorem margin1334 : marginCheck 14 (adjData adj1334) scaled1334.toList = true := Eq.refl true

private def vertices1334 : Vector code1334.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1334.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1334.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1334.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1334.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1334.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1334.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1334.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1334.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1334.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1334.extra 4))⟩]

private def edges1334 : List (code1334.Vertex × code1334.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1334.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1334.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1334.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1334.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1334.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1334.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1334.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1334.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1334.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1334.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1334.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1334.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1334.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1334.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1334.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1334.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1334.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1334.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1334.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1334.extra 4))⟩, Sum.inl 3)]

private theorem increasing1334 : MostafaCompact.increasing (vertices1334.toList.map (vertexKey code1334)) = true := Eq.refl true

private theorem verticesChecked1334 : (letI := codeOrder code1334; vertexVector code1334.Vertex) = vertices1334 :=
  vertexVector_of_increasing code1334 vertices1334 increasing1334

private theorem edgesChecked1334 : ((orderedEdges code1334) == edges1334) = true := Eq.refl true

private theorem adjRaw1334 : ((predecessorsFrom code1334 vertices1334 edges1334).toList == adj1334.toList) = true := Eq.refl true

private theorem adjChecked1334 : (letI := codeOrder code1334; indexedPredecessors code1334.graph) = adj1334 := by
  rw [← predecessorsFrom_eq, verticesChecked1334, beq_iff_eq.mp edgesChecked1334]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1334)

private theorem serial1334 : serialCode code1334 = [18, 288, 309, 560, 563] := Eq.refl [18, 288, 309, 560, 563]

private theorem decoded1334 : decodeKey 4 [18, 288, 309, 560, 563] = some code1334 := by
  rw [← serial1334]
  exact decodeKey_serial code1334 (by decide) (by decide +kernel)

private def code1335 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 5, 1, 2].get⟩

private def adj1335 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 12], [10, 11, 13], [2, 7], [6, 8], [7, 9], [8, 11], [4, 5], [5, 9], [4, 13], [5, 12]]

private def witness1335 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (7, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (6, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1335 : Vector Nat 14 := #v[0, 24, 80, 44, 56, 32, 34, 25, 19, 16, 24, 20, 13, 7]

private theorem bfs1335 : bfsCheck 14 (adjData adj1335) (witnessData witness1335) = true := Eq.refl true

private theorem scores1335 : scoresCheck 14 2 (witnessData witness1335) scaled1335.toList = true := Eq.refl true

private theorem margin1335 : marginCheck 14 (adjData adj1335) scaled1335.toList = true := Eq.refl true

private def vertices1335 : Vector code1335.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1335.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1335.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1335.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1335.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1335.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1335.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1335.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1335.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1335.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1335.extra 4))⟩]

private def edges1335 : List (code1335.Vertex × code1335.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1335.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1335.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1335.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1335.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1335.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1335.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1335.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1335.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1335.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1335.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1335.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1335.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1335.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1335.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1335.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1335.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1335.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1335.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1335.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1335.extra 4))⟩, Sum.inl 3)]

private theorem increasing1335 : MostafaCompact.increasing (vertices1335.toList.map (vertexKey code1335)) = true := Eq.refl true

private theorem verticesChecked1335 : (letI := codeOrder code1335; vertexVector code1335.Vertex) = vertices1335 :=
  vertexVector_of_increasing code1335 vertices1335 increasing1335

private theorem edgesChecked1335 : ((orderedEdges code1335) == edges1335) = true := Eq.refl true

private theorem adjRaw1335 : ((predecessorsFrom code1335 vertices1335 edges1335).toList == adj1335.toList) = true := Eq.refl true

private theorem adjChecked1335 : (letI := codeOrder code1335; indexedPredecessors code1335.graph) = adj1335 := by
  rw [← predecessorsFrom_eq, verticesChecked1335, beq_iff_eq.mp edgesChecked1335]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1335)

private theorem serial1335 : serialCode code1335 = [18, 288, 309, 561, 562] := Eq.refl [18, 288, 309, 561, 562]

private theorem decoded1335 : decodeKey 4 [18, 288, 309, 561, 562] = some code1335 := by
  rw [← serial1335]
  exact decodeKey_serial code1335 (by decide) (by decide +kernel)

private def code1336 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 6, 0, 2].get⟩

private def adj1336 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 11], [4, 12, 13], [2, 7], [6, 8], [7, 9], [8, 10], [9, 13], [4, 12], [5, 11], [5, 10]]

private def witness1336 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (5, 1), (6, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (4, 1), (5, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (3, 1), (4, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (5, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (4, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (0, 1), (1, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (0, 1)]]

private def scaled1336 : Vector Nat 14 := #v[0, 24, 82, 44, 60, 45, 36, 26, 18, 14, 18, 7, 4, 28]

private theorem bfs1336 : bfsCheck 14 (adjData adj1336) (witnessData witness1336) = true := Eq.refl true

private theorem scores1336 : scoresCheck 14 2 (witnessData witness1336) scaled1336.toList = true := Eq.refl true

private theorem margin1336 : marginCheck 14 (adjData adj1336) scaled1336.toList = true := Eq.refl true

private def vertices1336 : Vector code1336.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1336.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1336.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1336.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1336.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1336.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1336.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1336.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1336.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1336.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1336.extra 2))⟩]

private def edges1336 : List (code1336.Vertex × code1336.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1336.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1336.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1336.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1336.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1336.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1336.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1336.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1336.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1336.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1336.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1336.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1336.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1336.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1336.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1336.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1336.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1336.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1336.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1336.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1336.extra 4))⟩, Sum.inl 3)]

private theorem increasing1336 : MostafaCompact.increasing (vertices1336.toList.map (vertexKey code1336)) = true := Eq.refl true

private theorem verticesChecked1336 : (letI := codeOrder code1336; vertexVector code1336.Vertex) = vertices1336 :=
  vertexVector_of_increasing code1336 vertices1336 increasing1336

private theorem edgesChecked1336 : ((orderedEdges code1336) == edges1336) = true := Eq.refl true

private theorem adjRaw1336 : ((predecessorsFrom code1336 vertices1336 edges1336).toList == adj1336.toList) = true := Eq.refl true

private theorem adjChecked1336 : (letI := codeOrder code1336; indexedPredecessors code1336.graph) = adj1336 := by
  rw [← predecessorsFrom_eq, verticesChecked1336, beq_iff_eq.mp edgesChecked1336]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1336)

private theorem serial1336 : serialCode code1336 = [18, 288, 310, 560, 562] := Eq.refl [18, 288, 310, 560, 562]

private theorem decoded1336 : decodeKey 4 [18, 288, 310, 560, 562] = some code1336 := by
  rw [← serial1336]
  exact decodeKey_serial code1336 (by decide) (by decide +kernel)

private def code1337 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 6, 1, 1].get⟩

private def adj1337 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 12], [10, 12, 13], [2, 7], [6, 8], [7, 9], [8, 11], [4, 5], [9, 13], [4, 5], [5, 11]]

private def witness1337 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 1), (5, 1), (8, 3), (5, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (4, 1), (7, 3), (4, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (2, 1), (5, 3), (2, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (3, 1), (6, 3), (3, 1), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 3), (1, 1), (4, 2), (1, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (0, 1), (4, 2), (5, 3), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (5, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (5, 3), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 3), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (3, 1), (2, 2), (2, 1)], #v[(8, 3), (7, 3), (5, 3), (6, 3), (4, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (3, 1), (0, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1)]]

private def scaled1337 : Vector Nat 14 := #v[0, 72, 244, 132, 159, 105, 116, 90, 68, 54, 50, 56, 50, 76]

private theorem bfs1337 : bfsCheck 14 (adjData adj1337) (witnessData witness1337) = true := Eq.refl true

private theorem scores1337 : scoresCheck 14 6 (witnessData witness1337) scaled1337.toList = true := Eq.refl true

private theorem margin1337 : marginCheck 14 (adjData adj1337) scaled1337.toList = true := Eq.refl true

private def vertices1337 : Vector code1337.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1337.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1337.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1337.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1337.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1337.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1337.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1337.extra 3))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1337.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1337.extra 4))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1337.extra 2))⟩]

private def edges1337 : List (code1337.Vertex × code1337.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1337.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1337.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1337.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1337.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1337.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1337.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1337.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1337.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1337.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1337.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1337.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1337.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1337.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code1337.extra 2))⟩, Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1337.extra 2))⟩), (Sum.inr ⟨2, (⟨5, by decide⟩ : Fin (code1337.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1337.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1337.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1337.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1337.extra 4))⟩, Sum.inl 3)]

private theorem increasing1337 : MostafaCompact.increasing (vertices1337.toList.map (vertexKey code1337)) = true := Eq.refl true

private theorem verticesChecked1337 : (letI := codeOrder code1337; vertexVector code1337.Vertex) = vertices1337 :=
  vertexVector_of_increasing code1337 vertices1337 increasing1337

private theorem edgesChecked1337 : ((orderedEdges code1337) == edges1337) = true := Eq.refl true

private theorem adjRaw1337 : ((predecessorsFrom code1337 vertices1337 edges1337).toList == adj1337.toList) = true := Eq.refl true

private theorem adjChecked1337 : (letI := codeOrder code1337; indexedPredecessors code1337.graph) = adj1337 := by
  rw [← predecessorsFrom_eq, verticesChecked1337, beq_iff_eq.mp edgesChecked1337]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1337)

private theorem serial1337 : serialCode code1337 = [18, 288, 310, 561, 561] := Eq.refl [18, 288, 310, 561, 561]

private theorem decoded1337 : decodeKey 4 [18, 288, 310, 561, 561] = some code1337 := by
  rw [← serial1337]
  exact decodeKey_serial code1337 (by decide) (by decide +kernel)

private def code1338 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 0, 6].get⟩

private def adj1338 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 7, 13], [2, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [6, 12]]

private def witness1338 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (4, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 2), (5, 2), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1338 : Vector Nat 14 := #v[0, 24, 62, 44, 52, 32, 52, 32, 33, 21, 10, 10, 21, 33]

private theorem bfs1338 : bfsCheck 14 (adjData adj1338) (witnessData witness1338) = true := Eq.refl true

private theorem scores1338 : scoresCheck 14 2 (witnessData witness1338) scaled1338.toList = true := Eq.refl true

private theorem margin1338 : marginCheck 14 (adjData adj1338) scaled1338.toList = true := Eq.refl true

private def vertices1338 : Vector code1338.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1338.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1338.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1338.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1338.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1338.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1338.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1338.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1338.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1338.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1338.extra 4))⟩]

private def edges1338 : List (code1338.Vertex × code1338.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1338.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1338.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1338.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1338.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1338.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1338.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1338.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1338.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1338.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1338.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1338.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1338.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1338.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1338.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1338.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1338.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1338.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1338.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1338.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1338.extra 4))⟩, Sum.inl 3)]

private theorem increasing1338 : MostafaCompact.increasing (vertices1338.toList.map (vertexKey code1338)) = true := Eq.refl true

private theorem verticesChecked1338 : (letI := codeOrder code1338; vertexVector code1338.Vertex) = vertices1338 :=
  vertexVector_of_increasing code1338 vertices1338 increasing1338

private theorem edgesChecked1338 : ((orderedEdges code1338) == edges1338) = true := Eq.refl true

private theorem adjRaw1338 : ((predecessorsFrom code1338 vertices1338 edges1338).toList == adj1338.toList) = true := Eq.refl true

private theorem adjChecked1338 : (letI := codeOrder code1338; indexedPredecessors code1338.graph) = adj1338 := by
  rw [← predecessorsFrom_eq, verticesChecked1338, beq_iff_eq.mp edgesChecked1338]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1338)

private theorem serial1338 : serialCode code1338 = [18, 289, 305, 560, 566] := Eq.refl [18, 289, 305, 560, 566]

private theorem decoded1338 : decodeKey 4 [18, 289, 305, 560, 566] = some code1338 := by
  rw [← serial1338]
  exact decodeKey_serial code1338 (by decide) (by decide +kernel)

private def code1339 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 1, 5].get⟩

private def adj1339 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [7, 8, 13], [2, 6], [4, 6], [4, 10], [9, 11], [10, 12], [11, 13], [6, 12]]

private def witness1339 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (4, 2), (5, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (3, 1), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 2), (5, 3), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1339 : Vector Nat 14 := #v[0, 72, 202, 132, 143, 104, 143, 104, 43, 81, 47, 31, 47, 81]

private theorem bfs1339 : bfsCheck 14 (adjData adj1339) (witnessData witness1339) = true := Eq.refl true

private theorem scores1339 : scoresCheck 14 6 (witnessData witness1339) scaled1339.toList = true := Eq.refl true

private theorem margin1339 : marginCheck 14 (adjData adj1339) scaled1339.toList = true := Eq.refl true

private def vertices1339 : Vector code1339.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1339.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1339.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1339.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1339.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1339.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1339.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1339.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1339.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1339.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1339.extra 4))⟩]

private def edges1339 : List (code1339.Vertex × code1339.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1339.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1339.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1339.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1339.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1339.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1339.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1339.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1339.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1339.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1339.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1339.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1339.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1339.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1339.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1339.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1339.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1339.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1339.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1339.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1339.extra 4))⟩, Sum.inl 3)]

private theorem increasing1339 : MostafaCompact.increasing (vertices1339.toList.map (vertexKey code1339)) = true := Eq.refl true

private theorem verticesChecked1339 : (letI := codeOrder code1339; vertexVector code1339.Vertex) = vertices1339 :=
  vertexVector_of_increasing code1339 vertices1339 increasing1339

private theorem edgesChecked1339 : ((orderedEdges code1339) == edges1339) = true := Eq.refl true

private theorem adjRaw1339 : ((predecessorsFrom code1339 vertices1339 edges1339).toList == adj1339.toList) = true := Eq.refl true

private theorem adjChecked1339 : (letI := codeOrder code1339; indexedPredecessors code1339.graph) = adj1339 := by
  rw [← predecessorsFrom_eq, verticesChecked1339, beq_iff_eq.mp edgesChecked1339]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1339)

private theorem serial1339 : serialCode code1339 = [18, 289, 305, 561, 565] := Eq.refl [18, 289, 305, 561, 565]

private theorem decoded1339 : decodeKey 4 [18, 289, 305, 561, 565] = some code1339 := by
  rw [← serial1339]
  exact decodeKey_serial code1339 (by decide) (by decide +kernel)

private def code1340 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 2, 4].get⟩

private def adj1340 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 10], [2, 4], [7, 9, 13], [2, 6], [4, 9], [6, 8], [4, 11], [10, 12], [11, 13], [6, 12]]

private def witness1340 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (4, 2), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1340 : Vector Nat 14 := #v[0, 24, 70, 44, 45, 36, 45, 36, 11, 11, 21, 11, 11, 21]

private theorem bfs1340 : bfsCheck 14 (adjData adj1340) (witnessData witness1340) = true := Eq.refl true

private theorem scores1340 : scoresCheck 14 2 (witnessData witness1340) scaled1340.toList = true := Eq.refl true

private theorem margin1340 : marginCheck 14 (adjData adj1340) scaled1340.toList = true := Eq.refl true

private def vertices1340 : Vector code1340.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1340.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1340.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1340.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1340.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1340.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1340.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1340.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1340.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1340.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1340.extra 4))⟩]

private def edges1340 : List (code1340.Vertex × code1340.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1340.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1340.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1340.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1340.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1340.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1340.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1340.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1340.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1340.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1340.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1340.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1340.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1340.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1340.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1340.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1340.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1340.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1340.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1340.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1340.extra 4))⟩, Sum.inl 3)]

private theorem increasing1340 : MostafaCompact.increasing (vertices1340.toList.map (vertexKey code1340)) = true := Eq.refl true

private theorem verticesChecked1340 : (letI := codeOrder code1340; vertexVector code1340.Vertex) = vertices1340 :=
  vertexVector_of_increasing code1340 vertices1340 increasing1340

private theorem edgesChecked1340 : ((orderedEdges code1340) == edges1340) = true := Eq.refl true

private theorem adjRaw1340 : ((predecessorsFrom code1340 vertices1340 edges1340).toList == adj1340.toList) = true := Eq.refl true

private theorem adjChecked1340 : (letI := codeOrder code1340; indexedPredecessors code1340.graph) = adj1340 := by
  rw [← predecessorsFrom_eq, verticesChecked1340, beq_iff_eq.mp edgesChecked1340]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1340)

private theorem serial1340 : serialCode code1340 = [18, 289, 305, 562, 564] := Eq.refl [18, 289, 305, 562, 564]

private theorem decoded1340 : decodeKey 4 [18, 289, 305, 562, 564] = some code1340 := by
  rw [← serial1340]
  exact decodeKey_serial code1340 (by decide) (by decide +kernel)

private def code1341 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 3, 3].get⟩

private def adj1341 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 11], [2, 4], [7, 10, 13], [2, 6], [4, 9], [8, 10], [6, 9], [4, 12], [11, 13], [6, 12]]

private def witness1341 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 3), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 3), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1341 : Vector Nat 14 := #v[0, 72, 212, 132, 135, 110, 135, 110, 47, 32, 47, 47, 32, 47]

private theorem bfs1341 : bfsCheck 14 (adjData adj1341) (witnessData witness1341) = true := Eq.refl true

private theorem scores1341 : scoresCheck 14 6 (witnessData witness1341) scaled1341.toList = true := Eq.refl true

private theorem margin1341 : marginCheck 14 (adjData adj1341) scaled1341.toList = true := Eq.refl true

private def vertices1341 : Vector code1341.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1341.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1341.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1341.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1341.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1341.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1341.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1341.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1341.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1341.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1341.extra 4))⟩]

private def edges1341 : List (code1341.Vertex × code1341.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1341.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1341.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1341.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1341.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1341.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1341.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1341.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1341.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1341.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1341.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1341.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1341.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1341.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1341.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1341.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1341.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1341.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1341.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1341.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1341.extra 4))⟩, Sum.inl 3)]

private theorem increasing1341 : MostafaCompact.increasing (vertices1341.toList.map (vertexKey code1341)) = true := Eq.refl true

private theorem verticesChecked1341 : (letI := codeOrder code1341; vertexVector code1341.Vertex) = vertices1341 :=
  vertexVector_of_increasing code1341 vertices1341 increasing1341

private theorem edgesChecked1341 : ((orderedEdges code1341) == edges1341) = true := Eq.refl true

private theorem adjRaw1341 : ((predecessorsFrom code1341 vertices1341 edges1341).toList == adj1341.toList) = true := Eq.refl true

private theorem adjChecked1341 : (letI := codeOrder code1341; indexedPredecessors code1341.graph) = adj1341 := by
  rw [← predecessorsFrom_eq, verticesChecked1341, beq_iff_eq.mp edgesChecked1341]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1341)

private theorem serial1341 : serialCode code1341 = [18, 289, 305, 563, 563] := Eq.refl [18, 289, 305, 563, 563]

private theorem decoded1341 : decodeKey 4 [18, 289, 305, 563, 563] = some code1341 := by
  rw [← serial1341]
  exact decodeKey_serial code1341 (by decide) (by decide +kernel)

private def code1342 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 0, 5].get⟩

private def adj1342 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 8, 13], [2, 8], [6, 7], [4, 10], [9, 11], [10, 12], [11, 13], [6, 12]]

private def witness1342 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (4, 1), (3, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1342 : Vector Nat 14 := #v[0, 24, 66, 44, 63, 47, 48, 21, 23, 30, 16, 6, 10, 24]

private theorem bfs1342 : bfsCheck 14 (adjData adj1342) (witnessData witness1342) = true := Eq.refl true

private theorem scores1342 : scoresCheck 14 2 (witnessData witness1342) scaled1342.toList = true := Eq.refl true

private theorem margin1342 : marginCheck 14 (adjData adj1342) scaled1342.toList = true := Eq.refl true

private def vertices1342 : Vector code1342.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1342.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1342.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1342.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1342.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1342.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1342.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1342.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1342.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1342.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1342.extra 4))⟩]

private def edges1342 : List (code1342.Vertex × code1342.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1342.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1342.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1342.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1342.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1342.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1342.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1342.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1342.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1342.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1342.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1342.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1342.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1342.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1342.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1342.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1342.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1342.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1342.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1342.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1342.extra 4))⟩, Sum.inl 3)]

private theorem increasing1342 : MostafaCompact.increasing (vertices1342.toList.map (vertexKey code1342)) = true := Eq.refl true

private theorem verticesChecked1342 : (letI := codeOrder code1342; vertexVector code1342.Vertex) = vertices1342 :=
  vertexVector_of_increasing code1342 vertices1342 increasing1342

private theorem edgesChecked1342 : ((orderedEdges code1342) == edges1342) = true := Eq.refl true

private theorem adjRaw1342 : ((predecessorsFrom code1342 vertices1342 edges1342).toList == adj1342.toList) = true := Eq.refl true

private theorem adjChecked1342 : (letI := codeOrder code1342; indexedPredecessors code1342.graph) = adj1342 := by
  rw [← predecessorsFrom_eq, verticesChecked1342, beq_iff_eq.mp edgesChecked1342]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1342)

private theorem serial1342 : serialCode code1342 = [18, 289, 306, 560, 565] := Eq.refl [18, 289, 306, 560, 565]

private theorem decoded1342 : decodeKey 4 [18, 289, 306, 560, 565] = some code1342 := by
  rw [← serial1342]
  exact decodeKey_serial code1342 (by decide) (by decide +kernel)

private def code1343 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 1, 4].get⟩

private def adj1343 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 10], [2, 4], [8, 9, 13], [2, 8], [6, 7], [4, 6], [4, 11], [10, 12], [11, 13], [6, 12]]

private def witness1343 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (3, 1), (3, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (3, 1), (4, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1343 : Vector Nat 14 := #v[0, 24, 69, 44, 51, 41, 39, 30, 29, 14, 23, 12, 9, 17]

private theorem bfs1343 : bfsCheck 14 (adjData adj1343) (witnessData witness1343) = true := Eq.refl true

private theorem scores1343 : scoresCheck 14 2 (witnessData witness1343) scaled1343.toList = true := Eq.refl true

private theorem margin1343 : marginCheck 14 (adjData adj1343) scaled1343.toList = true := Eq.refl true

private def vertices1343 : Vector code1343.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1343.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1343.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1343.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1343.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1343.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1343.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1343.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1343.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1343.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1343.extra 4))⟩]

private def edges1343 : List (code1343.Vertex × code1343.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1343.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1343.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1343.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1343.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1343.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code1343.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1343.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1343.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1343.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1343.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1343.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1343.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1343.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1343.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1343.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1343.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1343.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1343.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1343.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1343.extra 4))⟩, Sum.inl 3)]

private theorem increasing1343 : MostafaCompact.increasing (vertices1343.toList.map (vertexKey code1343)) = true := Eq.refl true

private theorem verticesChecked1343 : (letI := codeOrder code1343; vertexVector code1343.Vertex) = vertices1343 :=
  vertexVector_of_increasing code1343 vertices1343 increasing1343

private theorem edgesChecked1343 : ((orderedEdges code1343) == edges1343) = true := Eq.refl true

private theorem adjRaw1343 : ((predecessorsFrom code1343 vertices1343 edges1343).toList == adj1343.toList) = true := Eq.refl true

private theorem adjChecked1343 : (letI := codeOrder code1343; indexedPredecessors code1343.graph) = adj1343 := by
  rw [← predecessorsFrom_eq, verticesChecked1343, beq_iff_eq.mp edgesChecked1343]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1343)

private theorem serial1343 : serialCode code1343 = [18, 289, 306, 561, 564] := Eq.refl [18, 289, 306, 561, 564]

private theorem decoded1343 : decodeKey 4 [18, 289, 306, 561, 564] = some code1343 := by
  rw [← serial1343]
  exact decodeKey_serial code1343 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1332).take 12 = [[18, 288, 308, 561, 563], [18, 288, 308, 562, 562], [18, 288, 309, 560, 563], [18, 288, 309, 561, 562], [18, 288, 310, 560, 562], [18, 288, 310, 561, 561], [18, 289, 305, 560, 566], [18, 289, 305, 561, 565], [18, 289, 305, 562, 564], [18, 289, 305, 563, 563], [18, 289, 306, 560, 565], [18, 289, 306, 561, 564]] :=
  Eq.refl [[18, 288, 308, 561, 563], [18, 288, 308, 562, 562], [18, 288, 309, 560, 563], [18, 288, 309, 561, 562], [18, 288, 310, 560, 562], [18, 288, 310, 561, 561], [18, 289, 305, 560, 566], [18, 289, 305, 561, 565], [18, 289, 305, 562, 564], [18, 289, 305, 563, 563], [18, 289, 306, 560, 565], [18, 289, 306, 561, 564]]

theorem slice1332 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1332 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1332 (MostafaFinal.strict_of_compact code1332 adj1332 witness1332
    scaled1332 6 adjChecked1332.symm bfs1332 scores1332 margin1332)
  (scoresOn_cons decoded1333 (MostafaFinal.strict_of_compact code1333 adj1333 witness1333
    scaled1333 2 adjChecked1333.symm bfs1333 scores1333 margin1333)
  (scoresOn_cons decoded1334 (MostafaFinal.strict_of_compact code1334 adj1334 witness1334
    scaled1334 2 adjChecked1334.symm bfs1334 scores1334 margin1334)
  (scoresOn_cons decoded1335 (MostafaFinal.strict_of_compact code1335 adj1335 witness1335
    scaled1335 2 adjChecked1335.symm bfs1335 scores1335 margin1335)
  (scoresOn_cons decoded1336 (MostafaFinal.strict_of_compact code1336 adj1336 witness1336
    scaled1336 2 adjChecked1336.symm bfs1336 scores1336 margin1336)
  (scoresOn_cons decoded1337 (MostafaFinal.strict_of_compact code1337 adj1337 witness1337
    scaled1337 6 adjChecked1337.symm bfs1337 scores1337 margin1337)
  (scoresOn_cons decoded1338 (MostafaFinal.strict_of_compact code1338 adj1338 witness1338
    scaled1338 2 adjChecked1338.symm bfs1338 scores1338 margin1338)
  (scoresOn_cons decoded1339 (MostafaFinal.strict_of_compact code1339 adj1339 witness1339
    scaled1339 6 adjChecked1339.symm bfs1339 scores1339 margin1339)
  (scoresOn_cons decoded1340 (MostafaFinal.strict_of_compact code1340 adj1340 witness1340
    scaled1340 2 adjChecked1340.symm bfs1340 scores1340 margin1340)
  (scoresOn_cons decoded1341 (MostafaFinal.strict_of_compact code1341 adj1341 witness1341
    scaled1341 6 adjChecked1341.symm bfs1341 scores1341 margin1341)
  (scoresOn_cons decoded1342 (MostafaFinal.strict_of_compact code1342 adj1342 witness1342
    scaled1342 2 adjChecked1342.symm bfs1342 scores1342 margin1342)
  (scoresOn_cons decoded1343 (MostafaFinal.strict_of_compact code1343 adj1343 witness1343
    scaled1343 2 adjChecked1343.symm bfs1343 scores1343 margin1343)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1332N12
