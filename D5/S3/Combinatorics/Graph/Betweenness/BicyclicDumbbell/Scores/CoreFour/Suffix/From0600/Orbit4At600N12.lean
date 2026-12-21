/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At600N12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 600 through 611. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At600N12

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code600 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 0, 2, 3, 3].get⟩

private def adj600 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 10], [7, 11, 13], [2, 7], [5, 6], [4, 9], [8, 10], [4, 9], [5, 12], [11, 13], [5, 12]]

private def witness600 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 1), (0, 1), (2, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (6, 2), (4, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (5, 1), (3, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (6, 2), (2, 2), (4, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (5, 1), (1, 1), (3, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled600 : Vector Nat 14 := #v[0, 48, 216, 88, 122, 122, 160, 144, 22, 2, 22, 22, 2, 22]

private theorem bfs600 : bfsCheck 14 (adjData adj600) (witnessData witness600) = true := Eq.refl true

private theorem scores600 : scoresCheck 14 4 (witnessData witness600) scaled600.toList = true := Eq.refl true

private theorem margin600 : marginCheck 14 (adjData adj600) scaled600.toList = true := Eq.refl true

private def vertices600 : Vector code600.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code600.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code600.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code600.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code600.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code600.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code600.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code600.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code600.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code600.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code600.extra 4))⟩]

private def edges600 : List (code600.Vertex × code600.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code600.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code600.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code600.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code600.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code600.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code600.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code600.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code600.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code600.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code600.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code600.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code600.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code600.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code600.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code600.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code600.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code600.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code600.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code600.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code600.extra 4))⟩, Sum.inl 3)]

private theorem increasing600 : MostafaCompact.increasing (vertices600.toList.map (vertexKey code600)) = true := Eq.refl true

private theorem verticesChecked600 : (letI := codeOrder code600; vertexVector code600.Vertex) = vertices600 :=
  vertexVector_of_increasing code600 vertices600 increasing600

private theorem edgesChecked600 : ((orderedEdges code600) == edges600) = true := Eq.refl true

private theorem adjRaw600 : ((predecessorsFrom code600 vertices600 edges600).toList == adj600.toList) = true := Eq.refl true

private theorem adjChecked600 : (letI := codeOrder code600; indexedPredecessors code600.graph) = adj600 := by
  rw [← predecessorsFrom_eq, verticesChecked600, beq_iff_eq.mp edgesChecked600]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw600)

private theorem serial600 : serialCode code600 = [18, 288, 306, 547, 819] := Eq.refl [18, 288, 306, 547, 819]

private theorem decoded600 : decodeKey 4 [18, 288, 306, 547, 819] = some code600 := by
  rw [← serial600]
  exact decodeKey_serial code600 (by decide) (by decide +kernel)

private def code601 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[2, 1, 1, 3, 3].get⟩

private def adj601 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 10], [2, 4], [7, 11, 13], [2, 6], [4, 9], [8, 10], [4, 9], [6, 12], [11, 13], [6, 12]]

private def witness601 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 2), (3, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (6, 2), (5, 2), (2, 2), (3, 2), (7, 2), (8, 4), (7, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled601 : Vector Nat 14 := #v[0, 48, 220, 88, 122, 144, 122, 144, 22, 2, 22, 22, 2, 22]

private theorem bfs601 : bfsCheck 14 (adjData adj601) (witnessData witness601) = true := Eq.refl true

private theorem scores601 : scoresCheck 14 4 (witnessData witness601) scaled601.toList = true := Eq.refl true

private theorem margin601 : marginCheck 14 (adjData adj601) scaled601.toList = true := Eq.refl true

private def vertices601 : Vector code601.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code601.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code601.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code601.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code601.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code601.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code601.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code601.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code601.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code601.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code601.extra 4))⟩]

private def edges601 : List (code601.Vertex × code601.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code601.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code601.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code601.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code601.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code601.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code601.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code601.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code601.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code601.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code601.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code601.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code601.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code601.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code601.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code601.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code601.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code601.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code601.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code601.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code601.extra 4))⟩, Sum.inl 3)]

private theorem increasing601 : MostafaCompact.increasing (vertices601.toList.map (vertexKey code601)) = true := Eq.refl true

private theorem verticesChecked601 : (letI := codeOrder code601; vertexVector code601.Vertex) = vertices601 :=
  vertexVector_of_increasing code601 vertices601 increasing601

private theorem edgesChecked601 : ((orderedEdges code601) == edges601) = true := Eq.refl true

private theorem adjRaw601 : ((predecessorsFrom code601 vertices601 edges601).toList == adj601.toList) = true := Eq.refl true

private theorem adjChecked601 : (letI := codeOrder code601; indexedPredecessors code601.graph) = adj601 := by
  rw [← predecessorsFrom_eq, verticesChecked601, beq_iff_eq.mp edgesChecked601]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw601)

private theorem serial601 : serialCode code601 = [18, 289, 305, 547, 819] := Eq.refl [18, 289, 305, 547, 819]

private theorem decoded601 : decodeKey 4 [18, 289, 305, 547, 819] = some code601 := by
  rw [← serial601]
  exact decodeKey_serial code601 (by decide) (by decide +kernel)

private def code602 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[3, 0, 0, 3, 4].get⟩

private def adj602 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 9], [2, 10, 13], [2, 3], [4, 8], [7, 9], [4, 8], [5, 11], [10, 12], [11, 13], [5, 12]]

private def witness602 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled602 : Vector Nat 14 := #v[0, 24, 112, 44, 61, 74, 60, 11, 1, 11, 20, 2, 2, 20]

private theorem bfs602 : bfsCheck 14 (adjData adj602) (witnessData witness602) = true := Eq.refl true

private theorem scores602 : scoresCheck 14 2 (witnessData witness602) scaled602.toList = true := Eq.refl true

private theorem margin602 : marginCheck 14 (adjData adj602) scaled602.toList = true := Eq.refl true

private def vertices602 : Vector code602.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code602.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code602.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code602.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code602.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code602.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code602.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code602.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code602.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code602.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code602.extra 4))⟩]

private def edges602 : List (code602.Vertex × code602.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code602.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code602.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code602.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code602.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code602.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code602.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code602.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code602.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code602.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code602.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code602.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code602.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code602.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code602.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code602.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code602.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code602.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code602.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code602.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code602.extra 4))⟩, Sum.inl 3)]

private theorem increasing602 : MostafaCompact.increasing (vertices602.toList.map (vertexKey code602)) = true := Eq.refl true

private theorem verticesChecked602 : (letI := codeOrder code602; vertexVector code602.Vertex) = vertices602 :=
  vertexVector_of_increasing code602 vertices602 increasing602

private theorem edgesChecked602 : ((orderedEdges code602) == edges602) = true := Eq.refl true

private theorem adjRaw602 : ((predecessorsFrom code602 vertices602 edges602).toList == adj602.toList) = true := Eq.refl true

private theorem adjChecked602 : (letI := codeOrder code602; indexedPredecessors code602.graph) = adj602 := by
  rw [← predecessorsFrom_eq, verticesChecked602, beq_iff_eq.mp edgesChecked602]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw602)

private theorem serial602 : serialCode code602 = [19, 288, 304, 547, 820] := Eq.refl [19, 288, 304, 547, 820]

private theorem decoded602 : decodeKey 4 [19, 288, 304, 547, 820] = some code602 := by
  rw [← serial602]
  exact decodeKey_serial code602 (by decide) (by decide +kernel)

private def code603 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[3, 0, 1, 3, 3].get⟩

private def adj603 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 10], [7, 11, 13], [2, 3], [2, 5], [4, 9], [8, 10], [4, 9], [5, 12], [11, 13], [5, 12]]

private def witness603 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 2), (5, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (5, 2), (4, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 4), (6, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (5, 2), (2, 2), (5, 2), (3, 2), (6, 2), (7, 4), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (4, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled603 : Vector Nat 14 := #v[0, 48, 224, 88, 122, 122, 120, 144, 22, 2, 22, 22, 2, 22]

private theorem bfs603 : bfsCheck 14 (adjData adj603) (witnessData witness603) = true := Eq.refl true

private theorem scores603 : scoresCheck 14 4 (witnessData witness603) scaled603.toList = true := Eq.refl true

private theorem margin603 : marginCheck 14 (adjData adj603) scaled603.toList = true := Eq.refl true

private def vertices603 : Vector code603.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code603.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code603.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code603.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code603.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code603.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code603.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code603.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code603.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code603.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code603.extra 4))⟩]

private def edges603 : List (code603.Vertex × code603.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code603.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code603.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code603.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code603.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code603.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code603.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code603.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code603.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code603.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code603.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code603.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code603.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code603.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code603.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code603.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code603.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code603.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code603.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code603.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code603.extra 4))⟩, Sum.inl 3)]

private theorem increasing603 : MostafaCompact.increasing (vertices603.toList.map (vertexKey code603)) = true := Eq.refl true

private theorem verticesChecked603 : (letI := codeOrder code603; vertexVector code603.Vertex) = vertices603 :=
  vertexVector_of_increasing code603 vertices603 increasing603

private theorem edgesChecked603 : ((orderedEdges code603) == edges603) = true := Eq.refl true

private theorem adjRaw603 : ((predecessorsFrom code603 vertices603 edges603).toList == adj603.toList) = true := Eq.refl true

private theorem adjChecked603 : (letI := codeOrder code603; indexedPredecessors code603.graph) = adj603 := by
  rw [← predecessorsFrom_eq, verticesChecked603, beq_iff_eq.mp edgesChecked603]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw603)

private theorem serial603 : serialCode code603 = [19, 288, 305, 547, 819] := Eq.refl [19, 288, 305, 547, 819]

private theorem decoded603 : decodeKey 4 [19, 288, 305, 547, 819] = some code603 := by
  rw [← serial603]
  exact decodeKey_serial code603 (by decide) (by decide +kernel)

private def code604 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[4, 0, 0, 3, 3].get⟩

private def adj604 : Vector (List (Fin 14)) 14 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 10], [2, 11, 13], [3, 7], [2, 6], [4, 9], [8, 10], [4, 9], [5, 12], [11, 13], [5, 12]]

private def witness604 : Vector (Vector (ℕ × ℕ) 14) 14 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (4, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 4), (5, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (4, 2), (2, 2), (5, 2), (4, 2), (5, 2), (6, 4), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 2), (1, 1), (0, 1)]]

private def scaled604 : Vector Nat 14 := #v[0, 48, 224, 88, 122, 122, 120, 144, 22, 2, 22, 22, 2, 22]

private theorem bfs604 : bfsCheck 14 (adjData adj604) (witnessData witness604) = true := Eq.refl true

private theorem scores604 : scoresCheck 14 4 (witnessData witness604) scaled604.toList = true := Eq.refl true

private theorem margin604 : marginCheck 14 (adjData adj604) scaled604.toList = true := Eq.refl true

private def vertices604 : Vector code604.Vertex 14 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code604.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code604.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code604.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code604.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code604.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code604.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code604.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code604.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code604.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code604.extra 4))⟩]

private def edges604 : List (code604.Vertex × code604.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code604.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code604.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code604.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code604.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code604.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code604.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code604.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code604.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code604.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code604.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code604.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code604.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code604.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code604.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code604.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code604.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code604.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code604.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code604.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code604.extra 4))⟩, Sum.inl 3)]

private theorem increasing604 : MostafaCompact.increasing (vertices604.toList.map (vertexKey code604)) = true := Eq.refl true

private theorem verticesChecked604 : (letI := codeOrder code604; vertexVector code604.Vertex) = vertices604 :=
  vertexVector_of_increasing code604 vertices604 increasing604

private theorem edgesChecked604 : ((orderedEdges code604) == edges604) = true := Eq.refl true

private theorem adjRaw604 : ((predecessorsFrom code604 vertices604 edges604).toList == adj604.toList) = true := Eq.refl true

private theorem adjChecked604 : (letI := codeOrder code604; indexedPredecessors code604.graph) = adj604 := by
  rw [← predecessorsFrom_eq, verticesChecked604, beq_iff_eq.mp edgesChecked604]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw604)

private theorem serial604 : serialCode code604 = [20, 288, 304, 547, 819] := Eq.refl [20, 288, 304, 547, 819]

private theorem decoded604 : decodeKey 4 [20, 288, 304, 547, 819] = some code604 := by
  rw [← serial604]
  exact decodeKey_serial code604 (by decide) (by decide +kernel)

private def code605 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 3, 8].get⟩

private def adj605 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 3], [1, 4, 6], [1, 7, 14], [2, 5], [4, 6], [2, 5], [3, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness605 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (2, 2), (4, 2), (1, 1), (0, 1), (1, 1), (5, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (6, 1), (4, 1), (7, 1), (8, 2), (7, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (6, 1), (4, 1), (7, 1), (8, 2), (7, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled605 : Vector Nat 15 := #v[0, 98, 67, 108, 12, 1, 12, 48, 36, 24, 12, 12, 24, 36, 48]

private theorem bfs605 : bfsCheck 15 (adjData adj605) (witnessData witness605) = true := Eq.refl true

private theorem scores605 : scoresCheck 15 2 (witnessData witness605) scaled605.toList = true := Eq.refl true

private theorem margin605 : marginCheck 15 (adjData adj605) scaled605.toList = true := Eq.refl true

private def vertices605 : Vector code605.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code605.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code605.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code605.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code605.extra 4))⟩]

private def edges605 : List (code605.Vertex × code605.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code605.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code605.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code605.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code605.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code605.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code605.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code605.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code605.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code605.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code605.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code605.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code605.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code605.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code605.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code605.extra 4))⟩, Sum.inl 3)]

private theorem increasing605 : MostafaCompact.increasing (vertices605.toList.map (vertexKey code605)) = true := Eq.refl true

private theorem verticesChecked605 : (letI := codeOrder code605; vertexVector code605.Vertex) = vertices605 :=
  vertexVector_of_increasing code605 vertices605 increasing605

private theorem edgesChecked605 : ((orderedEdges code605) == edges605) = true := Eq.refl true

private theorem adjRaw605 : ((predecessorsFrom code605 vertices605 edges605).toList == adj605.toList) = true := Eq.refl true

private theorem adjChecked605 : (letI := codeOrder code605; indexedPredecessors code605.graph) = adj605 := by
  rw [← predecessorsFrom_eq, verticesChecked605, beq_iff_eq.mp edgesChecked605]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw605)

private theorem serial605 : serialCode code605 = [16, 288, 304, 547, 824] := Eq.refl [16, 288, 304, 547, 824]

private theorem decoded605 : decodeKey 4 [16, 288, 304, 547, 824] = some code605 := by
  rw [← serial605]
  exact decodeKey_serial code605 (by decide) (by decide +kernel)

private def code606 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 4, 7].get⟩

private def adj606 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 3], [1, 4, 7], [1, 8, 14], [2, 5], [4, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness606 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (6, 2), (4, 2), (7, 2), (8, 2), (8, 2), (7, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled606 : Vector Nat 15 := #v[0, 106, 82, 107, 22, 2, 2, 22, 44, 30, 16, 9, 16, 30, 44]

private theorem bfs606 : bfsCheck 15 (adjData adj606) (witnessData witness606) = true := Eq.refl true

private theorem scores606 : scoresCheck 15 2 (witnessData witness606) scaled606.toList = true := Eq.refl true

private theorem margin606 : marginCheck 15 (adjData adj606) scaled606.toList = true := Eq.refl true

private def vertices606 : Vector code606.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code606.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code606.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code606.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code606.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code606.extra 4))⟩]

private def edges606 : List (code606.Vertex × code606.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code606.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code606.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code606.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code606.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code606.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code606.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code606.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code606.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code606.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code606.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code606.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code606.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code606.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code606.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code606.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code606.extra 4))⟩, Sum.inl 3)]

private theorem increasing606 : MostafaCompact.increasing (vertices606.toList.map (vertexKey code606)) = true := Eq.refl true

private theorem verticesChecked606 : (letI := codeOrder code606; vertexVector code606.Vertex) = vertices606 :=
  vertexVector_of_increasing code606 vertices606 increasing606

private theorem edgesChecked606 : ((orderedEdges code606) == edges606) = true := Eq.refl true

private theorem adjRaw606 : ((predecessorsFrom code606 vertices606 edges606).toList == adj606.toList) = true := Eq.refl true

private theorem adjChecked606 : (letI := codeOrder code606; indexedPredecessors code606.graph) = adj606 := by
  rw [← predecessorsFrom_eq, verticesChecked606, beq_iff_eq.mp edgesChecked606]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw606)

private theorem serial606 : serialCode code606 = [16, 288, 304, 548, 823] := Eq.refl [16, 288, 304, 548, 823]

private theorem decoded606 : decodeKey 4 [16, 288, 304, 548, 823] = some code606 := by
  rw [← serial606]
  exact decodeKey_serial code606 (by decide) (by decide +kernel)

private def code607 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 0, 5, 6].get⟩

private def adj607 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 3], [1, 4, 8], [1, 9, 14], [2, 5], [4, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness607 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (5, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (4, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled607 : Vector Nat 15 := #v[0, 110, 94, 102, 31, 13, 4, 13, 31, 38, 22, 6, 6, 22, 38]

private theorem bfs607 : bfsCheck 15 (adjData adj607) (witnessData witness607) = true := Eq.refl true

private theorem scores607 : scoresCheck 15 2 (witnessData witness607) scaled607.toList = true := Eq.refl true

private theorem margin607 : marginCheck 15 (adjData adj607) scaled607.toList = true := Eq.refl true

private def vertices607 : Vector code607.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code607.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code607.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code607.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code607.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code607.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code607.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code607.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code607.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code607.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code607.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code607.extra 4))⟩]

private def edges607 : List (code607.Vertex × code607.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code607.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code607.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code607.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code607.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code607.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code607.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code607.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code607.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code607.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code607.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code607.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code607.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code607.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code607.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code607.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code607.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code607.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code607.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code607.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code607.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code607.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code607.extra 4))⟩, Sum.inl 3)]

private theorem increasing607 : MostafaCompact.increasing (vertices607.toList.map (vertexKey code607)) = true := Eq.refl true

private theorem verticesChecked607 : (letI := codeOrder code607; vertexVector code607.Vertex) = vertices607 :=
  vertexVector_of_increasing code607 vertices607 increasing607

private theorem edgesChecked607 : ((orderedEdges code607) == edges607) = true := Eq.refl true

private theorem adjRaw607 : ((predecessorsFrom code607 vertices607 edges607).toList == adj607.toList) = true := Eq.refl true

private theorem adjChecked607 : (letI := codeOrder code607; indexedPredecessors code607.graph) = adj607 := by
  rw [← predecessorsFrom_eq, verticesChecked607, beq_iff_eq.mp edgesChecked607]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw607)

private theorem serial607 : serialCode code607 = [16, 288, 304, 549, 822] := Eq.refl [16, 288, 304, 549, 822]

private theorem decoded607 : decodeKey 4 [16, 288, 304, 549, 822] = some code607 := by
  rw [← serial607]
  exact decodeKey_serial code607 (by decide) (by decide +kernel)

private def code608 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 3, 7].get⟩

private def adj608 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 8, 14], [1, 3], [2, 6], [5, 7], [2, 6], [3, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness608 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (2, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (6, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (6, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 2), (6, 2), (7, 2), (4, 2), (5, 2), (8, 2), (9, 4), (8, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled608 : Vector Nat 15 := #v[0, 196, 134, 214, 192, 24, 2, 24, 88, 60, 32, 18, 32, 60, 88]

private theorem bfs608 : bfsCheck 15 (adjData adj608) (witnessData witness608) = true := Eq.refl true

private theorem scores608 : scoresCheck 15 4 (witnessData witness608) scaled608.toList = true := Eq.refl true

private theorem margin608 : marginCheck 15 (adjData adj608) scaled608.toList = true := Eq.refl true

private def vertices608 : Vector code608.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code608.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code608.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code608.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code608.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code608.extra 4))⟩]

private def edges608 : List (code608.Vertex × code608.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code608.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code608.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code608.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code608.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code608.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code608.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code608.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code608.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code608.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code608.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code608.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code608.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code608.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code608.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code608.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code608.extra 4))⟩, Sum.inl 3)]

private theorem increasing608 : MostafaCompact.increasing (vertices608.toList.map (vertexKey code608)) = true := Eq.refl true

private theorem verticesChecked608 : (letI := codeOrder code608; vertexVector code608.Vertex) = vertices608 :=
  vertexVector_of_increasing code608 vertices608 increasing608

private theorem edgesChecked608 : ((orderedEdges code608) == edges608) = true := Eq.refl true

private theorem adjRaw608 : ((predecessorsFrom code608 vertices608 edges608).toList == adj608.toList) = true := Eq.refl true

private theorem adjChecked608 : (letI := codeOrder code608; indexedPredecessors code608.graph) = adj608 := by
  rw [← predecessorsFrom_eq, verticesChecked608, beq_iff_eq.mp edgesChecked608]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw608)

private theorem serial608 : serialCode code608 = [16, 288, 305, 547, 823] := Eq.refl [16, 288, 305, 547, 823]

private theorem decoded608 : decodeKey 4 [16, 288, 305, 547, 823] = some code608 := by
  rw [← serial608]
  exact decodeKey_serial code608 (by decide) (by decide +kernel)

private def code609 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 4, 6].get⟩

private def adj609 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 9, 14], [1, 3], [2, 6], [5, 7], [6, 8], [2, 7], [3, 10], [9, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness609 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 1), (8, 1), (7, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled609 : Vector Nat 15 := #v[0, 53, 41, 51, 49, 11, 1, 1, 11, 19, 11, 3, 3, 11, 19]

private theorem bfs609 : bfsCheck 15 (adjData adj609) (witnessData witness609) = true := Eq.refl true

private theorem scores609 : scoresCheck 15 1 (witnessData witness609) scaled609.toList = true := Eq.refl true

private theorem margin609 : marginCheck 15 (adjData adj609) scaled609.toList = true := Eq.refl true

private def vertices609 : Vector code609.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code609.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code609.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code609.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code609.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code609.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code609.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code609.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code609.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code609.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code609.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code609.extra 4))⟩]

private def edges609 : List (code609.Vertex × code609.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code609.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code609.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code609.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code609.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code609.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code609.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code609.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code609.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code609.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code609.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code609.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code609.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code609.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code609.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code609.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code609.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code609.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code609.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code609.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code609.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code609.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code609.extra 4))⟩, Sum.inl 3)]

private theorem increasing609 : MostafaCompact.increasing (vertices609.toList.map (vertexKey code609)) = true := Eq.refl true

private theorem verticesChecked609 : (letI := codeOrder code609; vertexVector code609.Vertex) = vertices609 :=
  vertexVector_of_increasing code609 vertices609 increasing609

private theorem edgesChecked609 : ((orderedEdges code609) == edges609) = true := Eq.refl true

private theorem adjRaw609 : ((predecessorsFrom code609 vertices609 edges609).toList == adj609.toList) = true := Eq.refl true

private theorem adjChecked609 : (letI := codeOrder code609; indexedPredecessors code609.graph) = adj609 := by
  rw [← predecessorsFrom_eq, verticesChecked609, beq_iff_eq.mp edgesChecked609]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw609)

private theorem serial609 : serialCode code609 = [16, 288, 305, 548, 822] := Eq.refl [16, 288, 305, 548, 822]

private theorem decoded609 : decodeKey 4 [16, 288, 305, 548, 822] = some code609 := by
  rw [← serial609]
  exact decodeKey_serial code609 (by decide) (by decide +kernel)

private def code610 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 5, 5].get⟩

private def adj610 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 9], [4, 10, 14], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [2, 8], [3, 11], [10, 12], [11, 13], [12, 14], [3, 13]]

private def witness610 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (3, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (6, 2), (3, 2), (4, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled610 : Vector Nat 15 := #v[0, 220, 188, 188, 192, 62, 26, 8, 26, 62, 62, 26, 8, 26, 62]

private theorem bfs610 : bfsCheck 15 (adjData adj610) (witnessData witness610) = true := Eq.refl true

private theorem scores610 : scoresCheck 15 4 (witnessData witness610) scaled610.toList = true := Eq.refl true

private theorem margin610 : marginCheck 15 (adjData adj610) scaled610.toList = true := Eq.refl true

private def vertices610 : Vector code610.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code610.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code610.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code610.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code610.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code610.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code610.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code610.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code610.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code610.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code610.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code610.extra 4))⟩]

private def edges610 : List (code610.Vertex × code610.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code610.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code610.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code610.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code610.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code610.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code610.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code610.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code610.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code610.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code610.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code610.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code610.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code610.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code610.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code610.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code610.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code610.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code610.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code610.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code610.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code610.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code610.extra 4))⟩, Sum.inl 3)]

private theorem increasing610 : MostafaCompact.increasing (vertices610.toList.map (vertexKey code610)) = true := Eq.refl true

private theorem verticesChecked610 : (letI := codeOrder code610; vertexVector code610.Vertex) = vertices610 :=
  vertexVector_of_increasing code610 vertices610 increasing610

private theorem edgesChecked610 : ((orderedEdges code610) == edges610) = true := Eq.refl true

private theorem adjRaw610 : ((predecessorsFrom code610 vertices610 edges610).toList == adj610.toList) = true := Eq.refl true

private theorem adjChecked610 : (letI := codeOrder code610; indexedPredecessors code610.graph) = adj610 := by
  rw [← predecessorsFrom_eq, verticesChecked610, beq_iff_eq.mp edgesChecked610]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw610)

private theorem serial610 : serialCode code610 = [16, 288, 305, 549, 821] := Eq.refl [16, 288, 305, 549, 821]

private theorem decoded610 : decodeKey 4 [16, 288, 305, 549, 821] = some code610 := by
  rw [← serial610]
  exact decodeKey_serial code610 (by decide) (by decide +kernel)

private def code611 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 3, 2, 3].get, #v[0, 0, 1, 6, 4].get⟩

private def adj611 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2, 4], [1, 5, 14], [4, 10, 13], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 14], [3, 11], [10, 12], [11, 13], [3, 12], [2, 9]]

private def witness611 : Vector (Vector (ℕ × ℕ) 15) 15 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (1, 1), (2, 1), (2, 1), (1, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (7, 1), (7, 1), (6, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (1, 1), (0, 1), (1, 1), (2, 1), (6, 1)], #v[(5, 1), (4, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (2, 1), (1, 1), (0, 1), (1, 1), (6, 1)], #v[(4, 1), (3, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (2, 1), (2, 1), (1, 1), (0, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1), (0, 1)]]

private def scaled611 : Vector Nat 15 := #v[0, 55, 51, 41, 45, 19, 11, 3, 3, 11, 11, 1, 1, 11, 19]

private theorem bfs611 : bfsCheck 15 (adjData adj611) (witnessData witness611) = true := Eq.refl true

private theorem scores611 : scoresCheck 15 1 (witnessData witness611) scaled611.toList = true := Eq.refl true

private theorem margin611 : marginCheck 15 (adjData adj611) scaled611.toList = true := Eq.refl true

private def vertices611 : Vector code611.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code611.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code611.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code611.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code611.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code611.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code611.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code611.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code611.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code611.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code611.extra 4))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code611.extra 3))⟩]

private def edges611 : List (code611.Vertex × code611.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code611.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code611.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code611.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code611.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code611.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code611.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code611.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code611.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code611.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code611.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code611.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code611.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code611.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code611.extra 3))⟩, Sum.inl 2), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code611.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code611.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code611.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code611.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code611.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code611.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code611.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code611.extra 4))⟩, Sum.inl 3)]

private theorem increasing611 : MostafaCompact.increasing (vertices611.toList.map (vertexKey code611)) = true := Eq.refl true

private theorem verticesChecked611 : (letI := codeOrder code611; vertexVector code611.Vertex) = vertices611 :=
  vertexVector_of_increasing code611 vertices611 increasing611

private theorem edgesChecked611 : ((orderedEdges code611) == edges611) = true := Eq.refl true

private theorem adjRaw611 : ((predecessorsFrom code611 vertices611 edges611).toList == adj611.toList) = true := Eq.refl true

private theorem adjChecked611 : (letI := codeOrder code611; indexedPredecessors code611.graph) = adj611 := by
  rw [← predecessorsFrom_eq, verticesChecked611, beq_iff_eq.mp edgesChecked611]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw611)

private theorem serial611 : serialCode code611 = [16, 288, 305, 550, 820] := Eq.refl [16, 288, 305, 550, 820]

private theorem decoded611 : decodeKey 4 [16, 288, 305, 550, 820] = some code611 := by
  rw [← serial611]
  exact decodeKey_serial code611 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 600).take 12 = [[18, 288, 306, 547, 819], [18, 289, 305, 547, 819], [19, 288, 304, 547, 820], [19, 288, 305, 547, 819], [20, 288, 304, 547, 819], [16, 288, 304, 547, 824], [16, 288, 304, 548, 823], [16, 288, 304, 549, 822], [16, 288, 305, 547, 823], [16, 288, 305, 548, 822], [16, 288, 305, 549, 821], [16, 288, 305, 550, 820]] :=
  Eq.refl [[18, 288, 306, 547, 819], [18, 289, 305, 547, 819], [19, 288, 304, 547, 820], [19, 288, 305, 547, 819], [20, 288, 304, 547, 819], [16, 288, 304, 547, 824], [16, 288, 304, 548, 823], [16, 288, 304, 549, 822], [16, 288, 305, 547, 823], [16, 288, 305, 548, 822], [16, 288, 305, 549, 821], [16, 288, 305, 550, 820]]

theorem slice600 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 600 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded600 (MostafaFinal.strict_of_compact code600 adj600 witness600
    scaled600 4 adjChecked600.symm bfs600 scores600 margin600)
  (scoresOn_cons decoded601 (MostafaFinal.strict_of_compact code601 adj601 witness601
    scaled601 4 adjChecked601.symm bfs601 scores601 margin601)
  (scoresOn_cons decoded602 (MostafaFinal.strict_of_compact code602 adj602 witness602
    scaled602 2 adjChecked602.symm bfs602 scores602 margin602)
  (scoresOn_cons decoded603 (MostafaFinal.strict_of_compact code603 adj603 witness603
    scaled603 4 adjChecked603.symm bfs603 scores603 margin603)
  (scoresOn_cons decoded604 (MostafaFinal.strict_of_compact code604 adj604 witness604
    scaled604 4 adjChecked604.symm bfs604 scores604 margin604)
  (scoresOn_cons decoded605 (MostafaFinal.strict_of_compact code605 adj605 witness605
    scaled605 2 adjChecked605.symm bfs605 scores605 margin605)
  (scoresOn_cons decoded606 (MostafaFinal.strict_of_compact code606 adj606 witness606
    scaled606 2 adjChecked606.symm bfs606 scores606 margin606)
  (scoresOn_cons decoded607 (MostafaFinal.strict_of_compact code607 adj607 witness607
    scaled607 2 adjChecked607.symm bfs607 scores607 margin607)
  (scoresOn_cons decoded608 (MostafaFinal.strict_of_compact code608 adj608 witness608
    scaled608 4 adjChecked608.symm bfs608 scores608 margin608)
  (scoresOn_cons decoded609 (MostafaFinal.strict_of_compact code609 adj609 witness609
    scaled609 1 adjChecked609.symm bfs609 scores609 margin609)
  (scoresOn_cons decoded610 (MostafaFinal.strict_of_compact code610 adj610 witness610
    scaled610 4 adjChecked610.symm bfs610 scores610 margin610)
  (scoresOn_cons decoded611 (MostafaFinal.strict_of_compact code611 adj611 witness611
    scaled611 1 adjChecked611.symm bfs611 scores611 margin611)
  (scoresOn_nil 4)))))))))))))

end Orbit4At600N12
