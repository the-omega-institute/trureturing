/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From1008/Orbit4At1320N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 1320 through 1331. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At1320N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code1320 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 0, 7].get⟩

private def adj1320 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 6, 13], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1320 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1320 : Vector Nat 14 := #v[0, 24, 64, 44, 66, 48, 16, 40, 30, 20, 12, 14, 24, 34]

private theorem bfs1320 : bfsCheck 14 (adjData adj1320) (witnessData witness1320) = true := Eq.refl true

private theorem scores1320 : scoresCheck 14 2 (witnessData witness1320) scaled1320.toList = true := Eq.refl true

private theorem margin1320 : marginCheck 14 (adjData adj1320) scaled1320.toList = true := Eq.refl true

private def vertices1320 : Vector code1320.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1320.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1320.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1320.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1320.extra 4))⟩]

private def edges1320 : List (code1320.Vertex × code1320.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1320.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1320.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1320.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1320.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1320.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1320.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1320.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1320.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1320.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1320.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1320.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1320.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1320.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code1320.extra 4))⟩, Sum.inl 3)]

private theorem increasing1320 : MostafaCompact.increasing (vertices1320.toList.map (vertexKey code1320)) = true := Eq.refl true

private theorem verticesChecked1320 : (letI := codeOrder code1320; vertexVector code1320.Vertex) = vertices1320 :=
  vertexVector_of_increasing code1320 vertices1320 increasing1320

private theorem edgesChecked1320 : ((orderedEdges code1320) == edges1320) = true := Eq.refl true

private theorem adjRaw1320 : ((predecessorsFrom code1320 vertices1320 edges1320).toList == adj1320.toList) = true := Eq.refl true

private theorem adjChecked1320 : (letI := codeOrder code1320; indexedPredecessors code1320.graph) = adj1320 := by
  rw [← predecessorsFrom_eq, verticesChecked1320, beq_iff_eq.mp edgesChecked1320]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1320)

private theorem serial1320 : serialCode code1320 = [18, 288, 305, 560, 567] := Eq.refl [18, 288, 305, 560, 567]

private theorem decoded1320 : decodeKey 4 [18, 288, 305, 560, 567] = some code1320 := by
  rw [← serial1320]
  exact decodeKey_serial code1320 (by decide) (by decide +kernel)

private def code1321 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 1, 6].get⟩

private def adj1321 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [6, 7, 13], [2, 5], [4, 5], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1321 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1321 : Vector Nat 14 := #v[0, 24, 67, 44, 53, 41, 28, 12, 35, 25, 16, 13, 19, 29]

private theorem bfs1321 : bfsCheck 14 (adjData adj1321) (witnessData witness1321) = true := Eq.refl true

private theorem scores1321 : scoresCheck 14 2 (witnessData witness1321) scaled1321.toList = true := Eq.refl true

private theorem margin1321 : marginCheck 14 (adjData adj1321) scaled1321.toList = true := Eq.refl true

private def vertices1321 : Vector code1321.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1321.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1321.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1321.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1321.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1321.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1321.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1321.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1321.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1321.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1321.extra 4))⟩]

private def edges1321 : List (code1321.Vertex × code1321.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1321.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1321.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1321.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1321.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1321.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1321.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1321.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1321.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1321.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1321.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1321.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1321.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1321.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1321.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1321.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1321.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1321.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1321.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1321.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1321.extra 4))⟩, Sum.inl 3)]

private theorem increasing1321 : MostafaCompact.increasing (vertices1321.toList.map (vertexKey code1321)) = true := Eq.refl true

private theorem verticesChecked1321 : (letI := codeOrder code1321; vertexVector code1321.Vertex) = vertices1321 :=
  vertexVector_of_increasing code1321 vertices1321 increasing1321

private theorem edgesChecked1321 : ((orderedEdges code1321) == edges1321) = true := Eq.refl true

private theorem adjRaw1321 : ((predecessorsFrom code1321 vertices1321 edges1321).toList == adj1321.toList) = true := Eq.refl true

private theorem adjChecked1321 : (letI := codeOrder code1321; indexedPredecessors code1321.graph) = adj1321 := by
  rw [← predecessorsFrom_eq, verticesChecked1321, beq_iff_eq.mp edgesChecked1321]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1321)

private theorem serial1321 : serialCode code1321 = [18, 288, 305, 561, 566] := Eq.refl [18, 288, 305, 561, 566]

private theorem decoded1321 : decodeKey 4 [18, 288, 305, 561, 566] = some code1321 := by
  rw [← serial1321]
  exact decodeKey_serial code1321 (by decide) (by decide +kernel)

private def code1322 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 2, 5].get⟩

private def adj1322 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 8, 13], [2, 5], [4, 8], [5, 7], [4, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1322 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1322 : Vector Nat 14 := #v[0, 24, 70, 44, 53, 41, 31, 13, 10, 30, 20, 12, 14, 24]

private theorem bfs1322 : bfsCheck 14 (adjData adj1322) (witnessData witness1322) = true := Eq.refl true

private theorem scores1322 : scoresCheck 14 2 (witnessData witness1322) scaled1322.toList = true := Eq.refl true

private theorem margin1322 : marginCheck 14 (adjData adj1322) scaled1322.toList = true := Eq.refl true

private def vertices1322 : Vector code1322.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1322.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1322.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1322.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1322.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1322.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1322.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1322.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1322.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1322.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1322.extra 4))⟩]

private def edges1322 : List (code1322.Vertex × code1322.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1322.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1322.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1322.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1322.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1322.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1322.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1322.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1322.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1322.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1322.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1322.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1322.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1322.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1322.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1322.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1322.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1322.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1322.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1322.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1322.extra 4))⟩, Sum.inl 3)]

private theorem increasing1322 : MostafaCompact.increasing (vertices1322.toList.map (vertexKey code1322)) = true := Eq.refl true

private theorem verticesChecked1322 : (letI := codeOrder code1322; vertexVector code1322.Vertex) = vertices1322 :=
  vertexVector_of_increasing code1322 vertices1322 increasing1322

private theorem edgesChecked1322 : ((orderedEdges code1322) == edges1322) = true := Eq.refl true

private theorem adjRaw1322 : ((predecessorsFrom code1322 vertices1322 edges1322).toList == adj1322.toList) = true := Eq.refl true

private theorem adjChecked1322 : (letI := codeOrder code1322; indexedPredecessors code1322.graph) = adj1322 := by
  rw [← predecessorsFrom_eq, verticesChecked1322, beq_iff_eq.mp edgesChecked1322]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1322)

private theorem serial1322 : serialCode code1322 = [18, 288, 305, 562, 565] := Eq.refl [18, 288, 305, 562, 565]

private theorem decoded1322 : decodeKey 4 [18, 288, 305, 562, 565] = some code1322 := by
  rw [← serial1322]
  exact decodeKey_serial code1322 (by decide) (by decide +kernel)

private def code1323 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 3, 4].get⟩

private def adj1323 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 10], [6, 9, 13], [2, 5], [4, 8], [7, 9], [5, 8], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1323 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1323 : Vector Nat 14 := #v[0, 24, 71, 44, 54, 42, 32, 18, 10, 12, 24, 14, 11, 18]

private theorem bfs1323 : bfsCheck 14 (adjData adj1323) (witnessData witness1323) = true := Eq.refl true

private theorem scores1323 : scoresCheck 14 2 (witnessData witness1323) scaled1323.toList = true := Eq.refl true

private theorem margin1323 : marginCheck 14 (adjData adj1323) scaled1323.toList = true := Eq.refl true

private def vertices1323 : Vector code1323.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1323.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1323.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1323.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1323.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1323.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1323.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1323.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1323.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1323.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1323.extra 4))⟩]

private def edges1323 : List (code1323.Vertex × code1323.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1323.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1323.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1323.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1323.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1323.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1323.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1323.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1323.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1323.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1323.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1323.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1323.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1323.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1323.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1323.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1323.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1323.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1323.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1323.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1323.extra 4))⟩, Sum.inl 3)]

private theorem increasing1323 : MostafaCompact.increasing (vertices1323.toList.map (vertexKey code1323)) = true := Eq.refl true

private theorem verticesChecked1323 : (letI := codeOrder code1323; vertexVector code1323.Vertex) = vertices1323 :=
  vertexVector_of_increasing code1323 vertices1323 increasing1323

private theorem edgesChecked1323 : ((orderedEdges code1323) == edges1323) = true := Eq.refl true

private theorem adjRaw1323 : ((predecessorsFrom code1323 vertices1323 edges1323).toList == adj1323.toList) = true := Eq.refl true

private theorem adjChecked1323 : (letI := codeOrder code1323; indexedPredecessors code1323.graph) = adj1323 := by
  rw [← predecessorsFrom_eq, verticesChecked1323, beq_iff_eq.mp edgesChecked1323]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1323)

private theorem serial1323 : serialCode code1323 = [18, 288, 305, 563, 564] := Eq.refl [18, 288, 305, 563, 564]

private theorem decoded1323 : decodeKey 4 [18, 288, 305, 563, 564] = some code1323 := by
  rw [← serial1323]
  exact decodeKey_serial code1323 (by decide) (by decide +kernel)

private def code1324 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 0, 6].get⟩

private def adj1324 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 7, 13], [2, 7], [5, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1324 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 2), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1324 : Vector Nat 14 := #v[0, 24, 68, 44, 76, 49, 8, 8, 36, 24, 13, 10, 18, 30]

private theorem bfs1324 : bfsCheck 14 (adjData adj1324) (witnessData witness1324) = true := Eq.refl true

private theorem scores1324 : scoresCheck 14 2 (witnessData witness1324) scaled1324.toList = true := Eq.refl true

private theorem margin1324 : marginCheck 14 (adjData adj1324) scaled1324.toList = true := Eq.refl true

private def vertices1324 : Vector code1324.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1324.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1324.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1324.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1324.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1324.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1324.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1324.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1324.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1324.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1324.extra 4))⟩]

private def edges1324 : List (code1324.Vertex × code1324.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1324.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1324.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1324.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1324.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1324.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1324.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1324.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1324.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1324.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1324.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1324.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1324.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1324.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1324.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1324.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1324.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1324.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1324.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1324.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code1324.extra 4))⟩, Sum.inl 3)]

private theorem increasing1324 : MostafaCompact.increasing (vertices1324.toList.map (vertexKey code1324)) = true := Eq.refl true

private theorem verticesChecked1324 : (letI := codeOrder code1324; vertexVector code1324.Vertex) = vertices1324 :=
  vertexVector_of_increasing code1324 vertices1324 increasing1324

private theorem edgesChecked1324 : ((orderedEdges code1324) == edges1324) = true := Eq.refl true

private theorem adjRaw1324 : ((predecessorsFrom code1324 vertices1324 edges1324).toList == adj1324.toList) = true := Eq.refl true

private theorem adjChecked1324 : (letI := codeOrder code1324; indexedPredecessors code1324.graph) = adj1324 := by
  rw [← predecessorsFrom_eq, verticesChecked1324, beq_iff_eq.mp edgesChecked1324]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1324)

private theorem serial1324 : serialCode code1324 = [18, 288, 306, 560, 566] := Eq.refl [18, 288, 306, 560, 566]

private theorem decoded1324 : decodeKey 4 [18, 288, 306, 560, 566] = some code1324 := by
  rw [← serial1324]
  exact decodeKey_serial code1324 (by decide) (by decide +kernel)

private def code1325 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 1, 5].get⟩

private def adj1325 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [7, 8, 13], [2, 7], [5, 6], [4, 5], [4, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1325 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 1), (8, 3), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 3), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 2), (4, 1), (5, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (5, 2), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 3), (7, 3), (5, 3), (6, 3), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1325 : Vector Nat 14 := #v[0, 72, 212, 132, 191, 119, 64, 56, 67, 96, 62, 37, 38, 66]

private theorem bfs1325 : bfsCheck 14 (adjData adj1325) (witnessData witness1325) = true := Eq.refl true

private theorem scores1325 : scoresCheck 14 6 (witnessData witness1325) scaled1325.toList = true := Eq.refl true

private theorem margin1325 : marginCheck 14 (adjData adj1325) scaled1325.toList = true := Eq.refl true

private def vertices1325 : Vector code1325.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1325.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1325.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1325.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1325.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1325.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1325.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1325.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1325.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1325.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1325.extra 4))⟩]

private def edges1325 : List (code1325.Vertex × code1325.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1325.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1325.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1325.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1325.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1325.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1325.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1325.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1325.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1325.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1325.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1325.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1325.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1325.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1325.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1325.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1325.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1325.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1325.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1325.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1325.extra 4))⟩, Sum.inl 3)]

private theorem increasing1325 : MostafaCompact.increasing (vertices1325.toList.map (vertexKey code1325)) = true := Eq.refl true

private theorem verticesChecked1325 : (letI := codeOrder code1325; vertexVector code1325.Vertex) = vertices1325 :=
  vertexVector_of_increasing code1325 vertices1325 increasing1325

private theorem edgesChecked1325 : ((orderedEdges code1325) == edges1325) = true := Eq.refl true

private theorem adjRaw1325 : ((predecessorsFrom code1325 vertices1325 edges1325).toList == adj1325.toList) = true := Eq.refl true

private theorem adjChecked1325 : (letI := codeOrder code1325; indexedPredecessors code1325.graph) = adj1325 := by
  rw [← predecessorsFrom_eq, verticesChecked1325, beq_iff_eq.mp edgesChecked1325]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1325)

private theorem serial1325 : serialCode code1325 = [18, 288, 306, 561, 565] := Eq.refl [18, 288, 306, 561, 565]

private theorem decoded1325 : decodeKey 4 [18, 288, 306, 561, 565] = some code1325 := by
  rw [← serial1325]
  exact decodeKey_serial code1325 (by decide) (by decide +kernel)

private def code1326 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 2, 4].get⟩

private def adj1326 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 10], [7, 9, 13], [2, 7], [5, 6], [4, 9], [5, 8], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1326 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 2), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1326 : Vector Nat 14 := #v[0, 24, 72, 44, 57, 33, 28, 24, 17, 11, 27, 17, 11, 15]

private theorem bfs1326 : bfsCheck 14 (adjData adj1326) (witnessData witness1326) = true := Eq.refl true

private theorem scores1326 : scoresCheck 14 2 (witnessData witness1326) scaled1326.toList = true := Eq.refl true

private theorem margin1326 : marginCheck 14 (adjData adj1326) scaled1326.toList = true := Eq.refl true

private def vertices1326 : Vector code1326.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1326.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1326.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1326.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1326.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1326.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1326.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1326.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1326.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1326.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1326.extra 4))⟩]

private def edges1326 : List (code1326.Vertex × code1326.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1326.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1326.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1326.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1326.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1326.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1326.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1326.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1326.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1326.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1326.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1326.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1326.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1326.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1326.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1326.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1326.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1326.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1326.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1326.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1326.extra 4))⟩, Sum.inl 3)]

private theorem increasing1326 : MostafaCompact.increasing (vertices1326.toList.map (vertexKey code1326)) = true := Eq.refl true

private theorem verticesChecked1326 : (letI := codeOrder code1326; vertexVector code1326.Vertex) = vertices1326 :=
  vertexVector_of_increasing code1326 vertices1326 increasing1326

private theorem edgesChecked1326 : ((orderedEdges code1326) == edges1326) = true := Eq.refl true

private theorem adjRaw1326 : ((predecessorsFrom code1326 vertices1326 edges1326).toList == adj1326.toList) = true := Eq.refl true

private theorem adjChecked1326 : (letI := codeOrder code1326; indexedPredecessors code1326.graph) = adj1326 := by
  rw [← predecessorsFrom_eq, verticesChecked1326, beq_iff_eq.mp edgesChecked1326]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1326)

private theorem serial1326 : serialCode code1326 = [18, 288, 306, 562, 564] := Eq.refl [18, 288, 306, 562, 564]

private theorem decoded1326 : decodeKey 4 [18, 288, 306, 562, 564] = some code1326 := by
  rw [← serial1326]
  exact decodeKey_serial code1326 (by decide) (by decide +kernel)

private def code1327 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 3, 3].get⟩

private def adj1327 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 11], [7, 10, 13], [2, 7], [5, 6], [4, 9], [8, 10], [5, 9], [4, 12], [11, 13], [5, 12]]

private def witness1327 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (5, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (4, 1), (5, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 3), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 3), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1327 : Vector Nat 14 := #v[0, 72, 218, 132, 171, 99, 86, 74, 65, 41, 38, 65, 41, 38]

private theorem bfs1327 : bfsCheck 14 (adjData adj1327) (witnessData witness1327) = true := Eq.refl true

private theorem scores1327 : scoresCheck 14 6 (witnessData witness1327) scaled1327.toList = true := Eq.refl true

private theorem margin1327 : marginCheck 14 (adjData adj1327) scaled1327.toList = true := Eq.refl true

private def vertices1327 : Vector code1327.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1327.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1327.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1327.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1327.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1327.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1327.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1327.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1327.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1327.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1327.extra 4))⟩]

private def edges1327 : List (code1327.Vertex × code1327.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1327.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1327.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1327.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1327.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1327.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1327.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1327.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1327.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1327.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1327.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1327.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1327.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1327.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code1327.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1327.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1327.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1327.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1327.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1327.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1327.extra 4))⟩, Sum.inl 3)]

private theorem increasing1327 : MostafaCompact.increasing (vertices1327.toList.map (vertexKey code1327)) = true := Eq.refl true

private theorem verticesChecked1327 : (letI := codeOrder code1327; vertexVector code1327.Vertex) = vertices1327 :=
  vertexVector_of_increasing code1327 vertices1327 increasing1327

private theorem edgesChecked1327 : ((orderedEdges code1327) == edges1327) = true := Eq.refl true

private theorem adjRaw1327 : ((predecessorsFrom code1327 vertices1327 edges1327).toList == adj1327.toList) = true := Eq.refl true

private theorem adjChecked1327 : (letI := codeOrder code1327; indexedPredecessors code1327.graph) = adj1327 := by
  rw [← predecessorsFrom_eq, verticesChecked1327, beq_iff_eq.mp edgesChecked1327]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1327)

private theorem serial1327 : serialCode code1327 = [18, 288, 306, 563, 563] := Eq.refl [18, 288, 306, 563, 563]

private theorem decoded1327 : decodeKey 4 [18, 288, 306, 563, 563] = some code1327 := by
  rw [← serial1327]
  exact decodeKey_serial code1327 (by decide) (by decide +kernel)

private def code1328 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 0, 5].get⟩

private def adj1328 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 8, 13], [2, 7], [6, 8], [5, 7], [4, 10], [9, 11], [10, 12], [11, 13], [5, 12]]

private def witness1328 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1328 : Vector Nat 14 := #v[0, 24, 74, 44, 75, 51, 15, 9, 14, 30, 16, 6, 10, 24]

private theorem bfs1328 : bfsCheck 14 (adjData adj1328) (witnessData witness1328) = true := Eq.refl true

private theorem scores1328 : scoresCheck 14 2 (witnessData witness1328) scaled1328.toList = true := Eq.refl true

private theorem margin1328 : marginCheck 14 (adjData adj1328) scaled1328.toList = true := Eq.refl true

private def vertices1328 : Vector code1328.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1328.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1328.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1328.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1328.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1328.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1328.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1328.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1328.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1328.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1328.extra 4))⟩]

private def edges1328 : List (code1328.Vertex × code1328.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1328.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1328.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1328.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1328.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1328.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1328.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1328.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1328.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1328.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1328.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1328.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1328.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1328.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1328.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1328.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1328.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1328.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1328.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1328.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code1328.extra 4))⟩, Sum.inl 3)]

private theorem increasing1328 : MostafaCompact.increasing (vertices1328.toList.map (vertexKey code1328)) = true := Eq.refl true

private theorem verticesChecked1328 : (letI := codeOrder code1328; vertexVector code1328.Vertex) = vertices1328 :=
  vertexVector_of_increasing code1328 vertices1328 increasing1328

private theorem edgesChecked1328 : ((orderedEdges code1328) == edges1328) = true := Eq.refl true

private theorem adjRaw1328 : ((predecessorsFrom code1328 vertices1328 edges1328).toList == adj1328.toList) = true := Eq.refl true

private theorem adjChecked1328 : (letI := codeOrder code1328; indexedPredecessors code1328.graph) = adj1328 := by
  rw [← predecessorsFrom_eq, verticesChecked1328, beq_iff_eq.mp edgesChecked1328]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1328)

private theorem serial1328 : serialCode code1328 = [18, 288, 307, 560, 565] := Eq.refl [18, 288, 307, 560, 565]

private theorem decoded1328 : decodeKey 4 [18, 288, 307, 560, 565] = some code1328 := by
  rw [← serial1328]
  exact decodeKey_serial code1328 (by decide) (by decide +kernel)

private def code1329 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 1, 4].get⟩

private def adj1329 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 10], [8, 9, 13], [2, 7], [6, 8], [5, 7], [4, 5], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1329 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1329 : Vector Nat 14 := #v[0, 24, 74, 44, 66, 36, 21, 15, 14, 26, 26, 15, 9, 14]

private theorem bfs1329 : bfsCheck 14 (adjData adj1329) (witnessData witness1329) = true := Eq.refl true

private theorem scores1329 : scoresCheck 14 2 (witnessData witness1329) scaled1329.toList = true := Eq.refl true

private theorem margin1329 : marginCheck 14 (adjData adj1329) scaled1329.toList = true := Eq.refl true

private def vertices1329 : Vector code1329.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1329.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1329.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1329.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1329.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1329.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1329.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1329.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1329.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1329.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1329.extra 4))⟩]

private def edges1329 : List (code1329.Vertex × code1329.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1329.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1329.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1329.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1329.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1329.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1329.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1329.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1329.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1329.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1329.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1329.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1329.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1329.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1329.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1329.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1329.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1329.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1329.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1329.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1329.extra 4))⟩, Sum.inl 3)]

private theorem increasing1329 : MostafaCompact.increasing (vertices1329.toList.map (vertexKey code1329)) = true := Eq.refl true

private theorem verticesChecked1329 : (letI := codeOrder code1329; vertexVector code1329.Vertex) = vertices1329 :=
  vertexVector_of_increasing code1329 vertices1329 increasing1329

private theorem edgesChecked1329 : ((orderedEdges code1329) == edges1329) = true := Eq.refl true

private theorem adjRaw1329 : ((predecessorsFrom code1329 vertices1329 edges1329).toList == adj1329.toList) = true := Eq.refl true

private theorem adjChecked1329 : (letI := codeOrder code1329; indexedPredecessors code1329.graph) = adj1329 := by
  rw [← predecessorsFrom_eq, verticesChecked1329, beq_iff_eq.mp edgesChecked1329]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1329)

private theorem serial1329 : serialCode code1329 = [18, 288, 307, 561, 564] := Eq.refl [18, 288, 307, 561, 564]

private theorem decoded1329 : decodeKey 4 [18, 288, 307, 561, 564] = some code1329 := by
  rw [← serial1329]
  exact decodeKey_serial code1329 (by decide) (by decide +kernel)

private def code1330 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 2, 3].get⟩

private def adj1330 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 11], [8, 10, 13], [2, 7], [6, 8], [5, 7], [4, 10], [5, 9], [4, 12], [11, 13], [5, 12]]

private def witness1330 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 2), (4, 1), (5, 1), (6, 1), (5, 1), (6, 1), (5, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled1330 : Vector Nat 14 := #v[0, 24, 75, 44, 60, 27, 26, 20, 18, 20, 14, 24, 16, 12]

private theorem bfs1330 : bfsCheck 14 (adjData adj1330) (witnessData witness1330) = true := Eq.refl true

private theorem scores1330 : scoresCheck 14 2 (witnessData witness1330) scaled1330.toList = true := Eq.refl true

private theorem margin1330 : marginCheck 14 (adjData adj1330) scaled1330.toList = true := Eq.refl true

private def vertices1330 : Vector code1330.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1330.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1330.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1330.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1330.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1330.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1330.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1330.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1330.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1330.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1330.extra 4))⟩]

private def edges1330 : List (code1330.Vertex × code1330.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1330.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1330.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1330.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1330.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1330.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1330.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1330.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1330.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1330.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1330.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1330.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code1330.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1330.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code1330.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1330.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1330.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1330.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1330.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1330.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1330.extra 4))⟩, Sum.inl 3)]

private theorem increasing1330 : MostafaCompact.increasing (vertices1330.toList.map (vertexKey code1330)) = true := Eq.refl true

private theorem verticesChecked1330 : (letI := codeOrder code1330; vertexVector code1330.Vertex) = vertices1330 :=
  vertexVector_of_increasing code1330 vertices1330 increasing1330

private theorem edgesChecked1330 : ((orderedEdges code1330) == edges1330) = true := Eq.refl true

private theorem adjRaw1330 : ((predecessorsFrom code1330 vertices1330 edges1330).toList == adj1330.toList) = true := Eq.refl true

private theorem adjChecked1330 : (letI := codeOrder code1330; indexedPredecessors code1330.graph) = adj1330 := by
  rw [← predecessorsFrom_eq, verticesChecked1330, beq_iff_eq.mp edgesChecked1330]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1330)

private theorem serial1330 : serialCode code1330 = [18, 288, 307, 562, 563] := Eq.refl [18, 288, 307, 562, 563]

private theorem decoded1330 : decodeKey 4 [18, 288, 307, 562, 563] = some code1330 := by
  rw [← serial1330]
  exact decodeKey_serial code1330 (by decide) (by decide +kernel)

private def code1331 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 0, 4].get⟩

private def adj1331 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 10], [4, 9, 13], [2, 7], [6, 8], [7, 9], [5, 8], [4, 11], [10, 12], [11, 13], [5, 12]]

private def witness1331 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled1331 : Vector Nat 14 := #v[0, 24, 78, 44, 72, 51, 22, 12, 10, 18, 23, 9, 6, 17]

private theorem bfs1331 : bfsCheck 14 (adjData adj1331) (witnessData witness1331) = true := Eq.refl true

private theorem scores1331 : scoresCheck 14 2 (witnessData witness1331) scaled1331.toList = true := Eq.refl true

private theorem margin1331 : marginCheck 14 (adjData adj1331) scaled1331.toList = true := Eq.refl true

private def vertices1331 : Vector code1331.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1331.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1331.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1331.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1331.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1331.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1331.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1331.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1331.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1331.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1331.extra 4))⟩]

private def edges1331 : List (code1331.Vertex × code1331.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1331.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code1331.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1331.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code1331.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1331.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code1331.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1331.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code1331.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1331.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code1331.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1331.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code1331.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1331.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code1331.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1331.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code1331.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1331.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code1331.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1331.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code1331.extra 4))⟩, Sum.inl 3)]

private theorem increasing1331 : MostafaCompact.increasing (vertices1331.toList.map (vertexKey code1331)) = true := Eq.refl true

private theorem verticesChecked1331 : (letI := codeOrder code1331; vertexVector code1331.Vertex) = vertices1331 :=
  vertexVector_of_increasing code1331 vertices1331 increasing1331

private theorem edgesChecked1331 : ((orderedEdges code1331) == edges1331) = true := Eq.refl true

private theorem adjRaw1331 : ((predecessorsFrom code1331 vertices1331 edges1331).toList == adj1331.toList) = true := Eq.refl true

private theorem adjChecked1331 : (letI := codeOrder code1331; indexedPredecessors code1331.graph) = adj1331 := by
  rw [← predecessorsFrom_eq, verticesChecked1331, beq_iff_eq.mp edgesChecked1331]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw1331)

private theorem serial1331 : serialCode code1331 = [18, 288, 308, 560, 564] := Eq.refl [18, 288, 308, 560, 564]

private theorem decoded1331 : decodeKey 4 [18, 288, 308, 560, 564] = some code1331 := by
  rw [← serial1331]
  exact decodeKey_serial code1331 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 1320).take 12 = [[18, 288, 305, 560, 567], [18, 288, 305, 561, 566], [18, 288, 305, 562, 565], [18, 288, 305, 563, 564], [18, 288, 306, 560, 566], [18, 288, 306, 561, 565], [18, 288, 306, 562, 564], [18, 288, 306, 563, 563], [18, 288, 307, 560, 565], [18, 288, 307, 561, 564], [18, 288, 307, 562, 563], [18, 288, 308, 560, 564]] :=
  Eq.refl [[18, 288, 305, 560, 567], [18, 288, 305, 561, 566], [18, 288, 305, 562, 565], [18, 288, 305, 563, 564], [18, 288, 306, 560, 566], [18, 288, 306, 561, 565], [18, 288, 306, 562, 564], [18, 288, 306, 563, 563], [18, 288, 307, 560, 565], [18, 288, 307, 561, 564], [18, 288, 307, 562, 563], [18, 288, 308, 560, 564]]

theorem slice1320 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 1320 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded1320 (MostafaFinal.strict_of_compact code1320 adj1320 witness1320
    scaled1320 2 adjChecked1320.symm bfs1320 scores1320 margin1320)
  (scoresOn_cons decoded1321 (MostafaFinal.strict_of_compact code1321 adj1321 witness1321
    scaled1321 2 adjChecked1321.symm bfs1321 scores1321 margin1321)
  (scoresOn_cons decoded1322 (MostafaFinal.strict_of_compact code1322 adj1322 witness1322
    scaled1322 2 adjChecked1322.symm bfs1322 scores1322 margin1322)
  (scoresOn_cons decoded1323 (MostafaFinal.strict_of_compact code1323 adj1323 witness1323
    scaled1323 2 adjChecked1323.symm bfs1323 scores1323 margin1323)
  (scoresOn_cons decoded1324 (MostafaFinal.strict_of_compact code1324 adj1324 witness1324
    scaled1324 2 adjChecked1324.symm bfs1324 scores1324 margin1324)
  (scoresOn_cons decoded1325 (MostafaFinal.strict_of_compact code1325 adj1325 witness1325
    scaled1325 6 adjChecked1325.symm bfs1325 scores1325 margin1325)
  (scoresOn_cons decoded1326 (MostafaFinal.strict_of_compact code1326 adj1326 witness1326
    scaled1326 2 adjChecked1326.symm bfs1326 scores1326 margin1326)
  (scoresOn_cons decoded1327 (MostafaFinal.strict_of_compact code1327 adj1327 witness1327
    scaled1327 6 adjChecked1327.symm bfs1327 scores1327 margin1327)
  (scoresOn_cons decoded1328 (MostafaFinal.strict_of_compact code1328 adj1328 witness1328
    scaled1328 2 adjChecked1328.symm bfs1328 scores1328 margin1328)
  (scoresOn_cons decoded1329 (MostafaFinal.strict_of_compact code1329 adj1329 witness1329
    scaled1329 2 adjChecked1329.symm bfs1329 scores1329 margin1329)
  (scoresOn_cons decoded1330 (MostafaFinal.strict_of_compact code1330 adj1330 witness1330
    scaled1330 2 adjChecked1330.symm bfs1330 scores1330 margin1330)
  (scoresOn_cons decoded1331 (MostafaFinal.strict_of_compact code1331 adj1331 witness1331
    scaled1331 2 adjChecked1331.symm bfs1331 scores1331 margin1331)
  (scoresOn_nil 4)))))))))))))

end Orbit4At1320N12
