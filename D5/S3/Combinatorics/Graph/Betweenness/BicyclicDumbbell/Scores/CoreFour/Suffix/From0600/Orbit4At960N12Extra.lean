/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At960N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 960 through 971. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At960N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code960 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 2, 0, 2].get⟩

private def adj960 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 10], [2, 4], [4, 9, 11], [2, 3], [2, 9], [6, 8], [4, 11], [6, 10]]

private def witness960 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 3)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 2), (4, 1), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(8, 3), (7, 3), (4, 3), (6, 3), (2, 2), (3, 2), (1, 1), (5, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled960 : Vector Nat 12 := #v[0, 60, 182, 108, 96, 100, 60, 144, 58, 44, 16, 8]

private theorem bfs960 : bfsCheck 12 (adjData adj960) (witnessData witness960) = true := Eq.refl true

private theorem scores960 : scoresCheck 12 6 (witnessData witness960) scaled960.toList = true := Eq.refl true

private theorem margin960 : marginCheck 12 (adjData adj960) scaled960.toList = true := Eq.refl true

private def vertices960 : Vector code960.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code960.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code960.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code960.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code960.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code960.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code960.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code960.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code960.extra 4))⟩]

private def edges960 : List (code960.Vertex × code960.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code960.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code960.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code960.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code960.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code960.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code960.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code960.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code960.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code960.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code960.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code960.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code960.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code960.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code960.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code960.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code960.extra 4))⟩, Sum.inl 3)]

private theorem increasing960 : MostafaCompact.increasing (vertices960.toList.map (vertexKey code960)) = true := Eq.refl true

private theorem verticesChecked960 : (letI := codeOrder code960; vertexVector code960.Vertex) = vertices960 :=
  vertexVector_of_increasing code960 vertices960 increasing960

private theorem edgesChecked960 : ((orderedEdges code960) == edges960) = true := Eq.refl true

private theorem adjRaw960 : ((predecessorsFrom code960 vertices960 edges960).toList == adj960.toList) = true := Eq.refl true

private theorem adjChecked960 : (letI := codeOrder code960; indexedPredecessors code960.graph) = adj960 := by
  rw [← predecessorsFrom_eq, verticesChecked960, beq_iff_eq.mp edgesChecked960]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw960)

private theorem serial960 : serialCode code960 = [19, 289, 306, 560, 562] := Eq.refl [19, 289, 306, 560, 562]

private theorem decoded960 : decodeKey 4 [19, 289, 306, 560, 562] = some code960 := by
  rw [← serial960]
  exact decodeKey_serial code960 (by decide) (by decide +kernel)

private def code961 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 2, 1, 1].get⟩

private def adj961 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 10, 11], [2, 4], [9, 10, 11], [2, 3], [2, 9], [6, 8], [4, 6], [4, 6]]

private def witness961 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 2), (3, 2), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled961 : Vector Nat 12 := #v[0, 20, 62, 36, 27, 32, 11, 48, 22, 16, 3, 3]

private theorem bfs961 : bfsCheck 12 (adjData adj961) (witnessData witness961) = true := Eq.refl true

private theorem scores961 : scoresCheck 12 2 (witnessData witness961) scaled961.toList = true := Eq.refl true

private theorem margin961 : marginCheck 12 (adjData adj961) scaled961.toList = true := Eq.refl true

private def vertices961 : Vector code961.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code961.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code961.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code961.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code961.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code961.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code961.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code961.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code961.extra 4))⟩]

private def edges961 : List (code961.Vertex × code961.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code961.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code961.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code961.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code961.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code961.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code961.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code961.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code961.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code961.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code961.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code961.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code961.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code961.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code961.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code961.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code961.extra 4))⟩, Sum.inl 3)]

private theorem increasing961 : MostafaCompact.increasing (vertices961.toList.map (vertexKey code961)) = true := Eq.refl true

private theorem verticesChecked961 : (letI := codeOrder code961; vertexVector code961.Vertex) = vertices961 :=
  vertexVector_of_increasing code961 vertices961 increasing961

private theorem edgesChecked961 : ((orderedEdges code961) == edges961) = true := Eq.refl true

private theorem adjRaw961 : ((predecessorsFrom code961 vertices961 edges961).toList == adj961.toList) = true := Eq.refl true

private theorem adjChecked961 : (letI := codeOrder code961; indexedPredecessors code961.graph) = adj961 := by
  rw [← predecessorsFrom_eq, verticesChecked961, beq_iff_eq.mp edgesChecked961]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw961)

private theorem serial961 : serialCode code961 = [19, 289, 306, 561, 561] := Eq.refl [19, 289, 306, 561, 561]

private theorem decoded961 : decodeKey 4 [19, 289, 306, 561, 561] = some code961 := by
  rw [← serial961]
  exact decodeKey_serial code961 (by decide) (by decide +kernel)

private def code962 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 3, 0, 1].get⟩

private def adj962 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 11], [2, 4], [4, 10, 11], [2, 3], [2, 9], [8, 10], [6, 9], [4, 6]]

private def witness962 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled962 : Vector Nat 12 := #v[0, 20, 63, 36, 27, 33, 11, 48, 22, 15, 9, 0]

private theorem bfs962 : bfsCheck 12 (adjData adj962) (witnessData witness962) = true := Eq.refl true

private theorem scores962 : scoresCheck 12 2 (witnessData witness962) scaled962.toList = true := Eq.refl true

private theorem margin962 : marginCheck 12 (adjData adj962) scaled962.toList = true := Eq.refl true

private def vertices962 : Vector code962.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code962.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code962.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code962.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code962.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code962.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code962.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code962.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code962.extra 4))⟩]

private def edges962 : List (code962.Vertex × code962.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code962.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code962.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code962.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code962.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code962.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code962.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code962.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code962.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code962.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code962.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code962.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code962.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code962.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code962.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code962.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code962.extra 4))⟩, Sum.inl 3)]

private theorem increasing962 : MostafaCompact.increasing (vertices962.toList.map (vertexKey code962)) = true := Eq.refl true

private theorem verticesChecked962 : (letI := codeOrder code962; vertexVector code962.Vertex) = vertices962 :=
  vertexVector_of_increasing code962 vertices962 increasing962

private theorem edgesChecked962 : ((orderedEdges code962) == edges962) = true := Eq.refl true

private theorem adjRaw962 : ((predecessorsFrom code962 vertices962 edges962).toList == adj962.toList) = true := Eq.refl true

private theorem adjChecked962 : (letI := codeOrder code962; indexedPredecessors code962.graph) = adj962 := by
  rw [← predecessorsFrom_eq, verticesChecked962, beq_iff_eq.mp edgesChecked962]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw962)

private theorem serial962 : serialCode code962 = [19, 289, 307, 560, 561] := Eq.refl [19, 289, 307, 560, 561]

private theorem decoded962 : decodeKey 4 [19, 289, 307, 560, 561] = some code962 := by
  rw [← serial962]
  exact decodeKey_serial code962 (by decide) (by decide +kernel)

private def code963 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 2, 2, 0, 1].get⟩

private def adj963 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 8, 9], [1, 8], [6, 7, 11], [2, 7], [4, 10, 11], [4, 5], [2, 3], [2, 10], [6, 9], [4, 6]]

private def witness963 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (7, 1), (5, 1), (7, 1), (6, 1), (3, 1), (5, 1), (6, 1), (8, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (6, 1), (4, 1), (6, 1), (5, 1), (2, 1), (4, 1), (5, 1), (7, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (5, 1), (4, 1), (1, 1), (3, 1), (4, 1), (6, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (2, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (2, 1), (3, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled963 : Vector Nat 12 := #v[0, 20, 62, 36, 15, 27, 15, 21, 48, 27, 21, 0]

private theorem bfs963 : bfsCheck 12 (adjData adj963) (witnessData witness963) = true := Eq.refl true

private theorem scores963 : scoresCheck 12 2 (witnessData witness963) scaled963.toList = true := Eq.refl true

private theorem margin963 : marginCheck 12 (adjData adj963) scaled963.toList = true := Eq.refl true

private def vertices963 : Vector code963.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code963.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code963.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code963.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code963.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code963.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code963.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code963.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code963.extra 4))⟩]

private def edges963 : List (code963.Vertex × code963.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code963.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code963.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code963.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code963.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code963.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code963.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code963.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code963.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code963.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code963.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code963.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code963.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code963.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code963.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code963.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code963.extra 4))⟩, Sum.inl 3)]

private theorem increasing963 : MostafaCompact.increasing (vertices963.toList.map (vertexKey code963)) = true := Eq.refl true

private theorem verticesChecked963 : (letI := codeOrder code963; vertexVector code963.Vertex) = vertices963 :=
  vertexVector_of_increasing code963 vertices963 increasing963

private theorem edgesChecked963 : ((orderedEdges code963) == edges963) = true := Eq.refl true

private theorem adjRaw963 : ((predecessorsFrom code963 vertices963 edges963).toList == adj963.toList) = true := Eq.refl true

private theorem adjChecked963 : (letI := codeOrder code963; indexedPredecessors code963.graph) = adj963 := by
  rw [← predecessorsFrom_eq, verticesChecked963, beq_iff_eq.mp edgesChecked963]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw963)

private theorem serial963 : serialCode code963 = [19, 290, 306, 560, 561] := Eq.refl [19, 290, 306, 560, 561]

private theorem decoded963 : decodeKey 4 [19, 290, 306, 560, 561] = some code963 := by
  rw [← serial963]
  exact decodeKey_serial code963 (by decide) (by decide +kernel)

private def code964 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 0, 4].get⟩

private def adj964 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 5, 8], [2, 4, 11], [3, 7], [2, 6], [4, 9], [8, 10], [9, 11], [5, 10]]

private def witness964 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (3, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (3, 2), (2, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled964 : Vector Nat 12 := #v[0, 20, 60, 36, 28, 28, 48, 56, 16, 4, 4, 16]

private theorem bfs964 : bfsCheck 12 (adjData adj964) (witnessData witness964) = true := Eq.refl true

private theorem scores964 : scoresCheck 12 2 (witnessData witness964) scaled964.toList = true := Eq.refl true

private theorem margin964 : marginCheck 12 (adjData adj964) scaled964.toList = true := Eq.refl true

private def vertices964 : Vector code964.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code964.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code964.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code964.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code964.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code964.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code964.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code964.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code964.extra 4))⟩]

private def edges964 : List (code964.Vertex × code964.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code964.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code964.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code964.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code964.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code964.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code964.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code964.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code964.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code964.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code964.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code964.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code964.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code964.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code964.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code964.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code964.extra 4))⟩, Sum.inl 3)]

private theorem increasing964 : MostafaCompact.increasing (vertices964.toList.map (vertexKey code964)) = true := Eq.refl true

private theorem verticesChecked964 : (letI := codeOrder code964; vertexVector code964.Vertex) = vertices964 :=
  vertexVector_of_increasing code964 vertices964 increasing964

private theorem edgesChecked964 : ((orderedEdges code964) == edges964) = true := Eq.refl true

private theorem adjRaw964 : ((predecessorsFrom code964 vertices964 edges964).toList == adj964.toList) = true := Eq.refl true

private theorem adjChecked964 : (letI := codeOrder code964; indexedPredecessors code964.graph) = adj964 := by
  rw [← predecessorsFrom_eq, verticesChecked964, beq_iff_eq.mp edgesChecked964]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw964)

private theorem serial964 : serialCode code964 = [20, 288, 304, 560, 564] := Eq.refl [20, 288, 304, 560, 564]

private theorem decoded964 : decodeKey 4 [20, 288, 304, 560, 564] = some code964 := by
  rw [← serial964]
  exact decodeKey_serial code964 (by decide) (by decide +kernel)

private def code965 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 1, 3].get⟩

private def adj965 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 9], [2, 8, 11], [3, 7], [2, 6], [4, 5], [4, 10], [9, 11], [5, 10]]

private def witness965 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 2), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (1, 1), (4, 2), (3, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 3), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (2, 1), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 3), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled965 : Vector Nat 12 := #v[0, 60, 187, 108, 85, 85, 144, 168, 7, 29, 10, 29]

private theorem bfs965 : bfsCheck 12 (adjData adj965) (witnessData witness965) = true := Eq.refl true

private theorem scores965 : scoresCheck 12 6 (witnessData witness965) scaled965.toList = true := Eq.refl true

private theorem margin965 : marginCheck 12 (adjData adj965) scaled965.toList = true := Eq.refl true

private def vertices965 : Vector code965.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code965.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code965.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code965.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code965.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code965.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code965.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code965.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code965.extra 4))⟩]

private def edges965 : List (code965.Vertex × code965.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code965.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code965.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code965.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code965.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code965.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code965.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code965.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code965.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code965.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code965.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code965.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code965.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code965.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code965.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code965.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code965.extra 4))⟩, Sum.inl 3)]

private theorem increasing965 : MostafaCompact.increasing (vertices965.toList.map (vertexKey code965)) = true := Eq.refl true

private theorem verticesChecked965 : (letI := codeOrder code965; vertexVector code965.Vertex) = vertices965 :=
  vertexVector_of_increasing code965 vertices965 increasing965

private theorem edgesChecked965 : ((orderedEdges code965) == edges965) = true := Eq.refl true

private theorem adjRaw965 : ((predecessorsFrom code965 vertices965 edges965).toList == adj965.toList) = true := Eq.refl true

private theorem adjChecked965 : (letI := codeOrder code965; indexedPredecessors code965.graph) = adj965 := by
  rw [← predecessorsFrom_eq, verticesChecked965, beq_iff_eq.mp edgesChecked965]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw965)

private theorem serial965 : serialCode code965 = [20, 288, 304, 561, 563] := Eq.refl [20, 288, 304, 561, 563]

private theorem decoded965 : decodeKey 4 [20, 288, 304, 561, 563] = some code965 := by
  rw [← serial965]
  exact decodeKey_serial code965 (by decide) (by decide +kernel)

private def code966 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 2, 2].get⟩

private def adj966 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 10], [2, 9, 11], [3, 7], [2, 6], [4, 9], [5, 8], [4, 11], [5, 10]]

private def witness966 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (7, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (6, 1), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled966 : Vector Nat 12 := #v[0, 20, 62, 36, 28, 28, 48, 56, 3, 3, 3, 3]

private theorem bfs966 : bfsCheck 12 (adjData adj966) (witnessData witness966) = true := Eq.refl true

private theorem scores966 : scoresCheck 12 2 (witnessData witness966) scaled966.toList = true := Eq.refl true

private theorem margin966 : marginCheck 12 (adjData adj966) scaled966.toList = true := Eq.refl true

private def vertices966 : Vector code966.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code966.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code966.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code966.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code966.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code966.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code966.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code966.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code966.extra 4))⟩]

private def edges966 : List (code966.Vertex × code966.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code966.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code966.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code966.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code966.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code966.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code966.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code966.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code966.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code966.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code966.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code966.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code966.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code966.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code966.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code966.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code966.extra 4))⟩, Sum.inl 3)]

private theorem increasing966 : MostafaCompact.increasing (vertices966.toList.map (vertexKey code966)) = true := Eq.refl true

private theorem verticesChecked966 : (letI := codeOrder code966; vertexVector code966.Vertex) = vertices966 :=
  vertexVector_of_increasing code966 vertices966 increasing966

private theorem edgesChecked966 : ((orderedEdges code966) == edges966) = true := Eq.refl true

private theorem adjRaw966 : ((predecessorsFrom code966 vertices966 edges966).toList == adj966.toList) = true := Eq.refl true

private theorem adjChecked966 : (letI := codeOrder code966; indexedPredecessors code966.graph) = adj966 := by
  rw [← predecessorsFrom_eq, verticesChecked966, beq_iff_eq.mp edgesChecked966]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw966)

private theorem serial966 : serialCode code966 = [20, 288, 304, 562, 562] := Eq.refl [20, 288, 304, 562, 562]

private theorem decoded966 : decodeKey 4 [20, 288, 304, 562, 562] = some code966 := by
  rw [← serial966]
  exact decodeKey_serial code966 (by decide) (by decide +kernel)

private def code967 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 0, 3].get⟩

private def adj967 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 5, 9], [4, 7, 11], [3, 8], [2, 5], [2, 6], [4, 10], [9, 11], [5, 10]]

private def witness967 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (3, 1), (6, 1), (4, 1), (7, 1), (8, 1), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (2, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (4, 2), (1, 1), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 1), (2, 1), (5, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled967 : Vector Nat 12 := #v[0, 20, 62, 36, 40, 20, 48, 12, 56, 14, 2, 4]

private theorem bfs967 : bfsCheck 12 (adjData adj967) (witnessData witness967) = true := Eq.refl true

private theorem scores967 : scoresCheck 12 2 (witnessData witness967) scaled967.toList = true := Eq.refl true

private theorem margin967 : marginCheck 12 (adjData adj967) scaled967.toList = true := Eq.refl true

private def vertices967 : Vector code967.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code967.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code967.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code967.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code967.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code967.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code967.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code967.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code967.extra 4))⟩]

private def edges967 : List (code967.Vertex × code967.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code967.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code967.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code967.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code967.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code967.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code967.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code967.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code967.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code967.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code967.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code967.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code967.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code967.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code967.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code967.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code967.extra 4))⟩, Sum.inl 3)]

private theorem increasing967 : MostafaCompact.increasing (vertices967.toList.map (vertexKey code967)) = true := Eq.refl true

private theorem verticesChecked967 : (letI := codeOrder code967; vertexVector code967.Vertex) = vertices967 :=
  vertexVector_of_increasing code967 vertices967 increasing967

private theorem edgesChecked967 : ((orderedEdges code967) == edges967) = true := Eq.refl true

private theorem adjRaw967 : ((predecessorsFrom code967 vertices967 edges967).toList == adj967.toList) = true := Eq.refl true

private theorem adjChecked967 : (letI := codeOrder code967; indexedPredecessors code967.graph) = adj967 := by
  rw [← predecessorsFrom_eq, verticesChecked967, beq_iff_eq.mp edgesChecked967]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw967)

private theorem serial967 : serialCode code967 = [20, 288, 305, 560, 563] := Eq.refl [20, 288, 305, 560, 563]

private theorem decoded967 : decodeKey 4 [20, 288, 305, 560, 563] = some code967 := by
  rw [← serial967]
  exact decodeKey_serial code967 (by decide) (by decide +kernel)

private def code968 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 1, 2].get⟩

private def adj968 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 9, 10], [7, 9, 11], [3, 8], [2, 5], [2, 6], [4, 5], [4, 11], [5, 10]]

private def witness968 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (7, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (6, 1), (6, 1), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled968 : Vector Nat 12 := #v[0, 20, 63, 36, 33, 13, 48, 18, 56, 2, 8, 3]

private theorem bfs968 : bfsCheck 12 (adjData adj968) (witnessData witness968) = true := Eq.refl true

private theorem scores968 : scoresCheck 12 2 (witnessData witness968) scaled968.toList = true := Eq.refl true

private theorem margin968 : marginCheck 12 (adjData adj968) scaled968.toList = true := Eq.refl true

private def vertices968 : Vector code968.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code968.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code968.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code968.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code968.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code968.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code968.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code968.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code968.extra 4))⟩]

private def edges968 : List (code968.Vertex × code968.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code968.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code968.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code968.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code968.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code968.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code968.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code968.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code968.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code968.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code968.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code968.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code968.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code968.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code968.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code968.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code968.extra 4))⟩, Sum.inl 3)]

private theorem increasing968 : MostafaCompact.increasing (vertices968.toList.map (vertexKey code968)) = true := Eq.refl true

private theorem verticesChecked968 : (letI := codeOrder code968; vertexVector code968.Vertex) = vertices968 :=
  vertexVector_of_increasing code968 vertices968 increasing968

private theorem edgesChecked968 : ((orderedEdges code968) == edges968) = true := Eq.refl true

private theorem adjRaw968 : ((predecessorsFrom code968 vertices968 edges968).toList == adj968.toList) = true := Eq.refl true

private theorem adjChecked968 : (letI := codeOrder code968; indexedPredecessors code968.graph) = adj968 := by
  rw [← predecessorsFrom_eq, verticesChecked968, beq_iff_eq.mp edgesChecked968]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw968)

private theorem serial968 : serialCode code968 = [20, 288, 305, 561, 562] := Eq.refl [20, 288, 305, 561, 562]

private theorem decoded968 : decodeKey 4 [20, 288, 305, 561, 562] = some code968 := by
  rw [← serial968]
  exact decodeKey_serial code968 (by decide) (by decide +kernel)

private def code969 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 2, 0, 2].get⟩

private def adj969 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 8, 11], [3, 9], [2, 8], [5, 7], [2, 6], [4, 11], [5, 10]]

private def witness969 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (4, 1), (7, 1), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 1), (3, 2), (3, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 2), (1, 1), (5, 2), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1)]]

private def scaled969 : Vector Nat 12 := #v[0, 20, 64, 36, 40, 15, 48, 12, 4, 56, 7, 2]

private theorem bfs969 : bfsCheck 12 (adjData adj969) (witnessData witness969) = true := Eq.refl true

private theorem scores969 : scoresCheck 12 2 (witnessData witness969) scaled969.toList = true := Eq.refl true

private theorem margin969 : marginCheck 12 (adjData adj969) scaled969.toList = true := Eq.refl true

private def vertices969 : Vector code969.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code969.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code969.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code969.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code969.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code969.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code969.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code969.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code969.extra 4))⟩]

private def edges969 : List (code969.Vertex × code969.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code969.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code969.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code969.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code969.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code969.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code969.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code969.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code969.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code969.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code969.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code969.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code969.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code969.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code969.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code969.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code969.extra 4))⟩, Sum.inl 3)]

private theorem increasing969 : MostafaCompact.increasing (vertices969.toList.map (vertexKey code969)) = true := Eq.refl true

private theorem verticesChecked969 : (letI := codeOrder code969; vertexVector code969.Vertex) = vertices969 :=
  vertexVector_of_increasing code969 vertices969 increasing969

private theorem edgesChecked969 : ((orderedEdges code969) == edges969) = true := Eq.refl true

private theorem adjRaw969 : ((predecessorsFrom code969 vertices969 edges969).toList == adj969.toList) = true := Eq.refl true

private theorem adjChecked969 : (letI := codeOrder code969; indexedPredecessors code969.graph) = adj969 := by
  rw [← predecessorsFrom_eq, verticesChecked969, beq_iff_eq.mp edgesChecked969]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw969)

private theorem serial969 : serialCode code969 = [20, 288, 306, 560, 562] := Eq.refl [20, 288, 306, 560, 562]

private theorem decoded969 : decodeKey 4 [20, 288, 306, 560, 562] = some code969 := by
  rw [← serial969]
  exact decodeKey_serial code969 (by decide) (by decide +kernel)

private def code970 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 2, 1, 1].get⟩

private def adj970 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 10, 11], [8, 10, 11], [3, 9], [2, 8], [5, 7], [2, 6], [4, 5], [4, 5]]

private def witness970 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (8, 3), (3, 1), (6, 1), (7, 1), (4, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (7, 3), (2, 1), (5, 1), (6, 1), (3, 1), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (3, 3), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (6, 3), (1, 1), (4, 1), (5, 1), (2, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 2), (3, 1), (2, 1), (3, 3), (2, 1), (1, 1), (1, 1)], #v[(8, 3), (7, 3), (3, 3), (6, 3), (2, 2), (0, 1), (5, 3), (2, 1), (1, 1), (4, 3), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (5, 3), (0, 1), (3, 1), (4, 1), (1, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 3), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 3), (1, 1), (2, 1), (3, 1), (0, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (0, 1), (2, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (2, 2), (0, 1)]]

private def scaled970 : Vector Nat 12 := #v[0, 60, 194, 108, 105, 25, 144, 50, 24, 168, 17, 17]

private theorem bfs970 : bfsCheck 12 (adjData adj970) (witnessData witness970) = true := Eq.refl true

private theorem scores970 : scoresCheck 12 6 (witnessData witness970) scaled970.toList = true := Eq.refl true

private theorem margin970 : marginCheck 12 (adjData adj970) scaled970.toList = true := Eq.refl true

private def vertices970 : Vector code970.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code970.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code970.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code970.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code970.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code970.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code970.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code970.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code970.extra 4))⟩]

private def edges970 : List (code970.Vertex × code970.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code970.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code970.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code970.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code970.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code970.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code970.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code970.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code970.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code970.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code970.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code970.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code970.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code970.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code970.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code970.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code970.extra 4))⟩, Sum.inl 3)]

private theorem increasing970 : MostafaCompact.increasing (vertices970.toList.map (vertexKey code970)) = true := Eq.refl true

private theorem verticesChecked970 : (letI := codeOrder code970; vertexVector code970.Vertex) = vertices970 :=
  vertexVector_of_increasing code970 vertices970 increasing970

private theorem edgesChecked970 : ((orderedEdges code970) == edges970) = true := Eq.refl true

private theorem adjRaw970 : ((predecessorsFrom code970 vertices970 edges970).toList == adj970.toList) = true := Eq.refl true

private theorem adjChecked970 : (letI := codeOrder code970; indexedPredecessors code970.graph) = adj970 := by
  rw [← predecessorsFrom_eq, verticesChecked970, beq_iff_eq.mp edgesChecked970]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw970)

private theorem serial970 : serialCode code970 = [20, 288, 306, 561, 561] := Eq.refl [20, 288, 306, 561, 561]

private theorem decoded970 : decodeKey 4 [20, 288, 306, 561, 561] = some code970 := by
  rw [← serial970]
  exact decodeKey_serial code970 (by decide) (by decide +kernel)

private def code971 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 3, 0, 1].get⟩

private def adj971 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 11], [4, 9, 11], [3, 10], [2, 8], [7, 9], [5, 8], [2, 6], [4, 5]]

private def witness971 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 1), (3, 1), (6, 1), (7, 1), (8, 2), (4, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 1), (2, 1), (5, 1), (6, 1), (7, 2), (3, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 1), (0, 1), (3, 1), (4, 1), (5, 2), (1, 1), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (3, 2), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (1, 1), (5, 2), (2, 1), (1, 1), (0, 1), (4, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1)]]

private def scaled971 : Vector Nat 12 := #v[0, 20, 66, 36, 33, 13, 48, 19, 9, 6, 56, 0]

private theorem bfs971 : bfsCheck 12 (adjData adj971) (witnessData witness971) = true := Eq.refl true

private theorem scores971 : scoresCheck 12 2 (witnessData witness971) scaled971.toList = true := Eq.refl true

private theorem margin971 : marginCheck 12 (adjData adj971) scaled971.toList = true := Eq.refl true

private def vertices971 : Vector code971.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code971.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code971.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code971.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code971.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code971.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code971.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code971.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code971.extra 4))⟩]

private def edges971 : List (code971.Vertex × code971.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code971.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code971.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code971.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code971.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code971.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code971.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code971.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code971.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code971.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code971.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code971.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code971.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code971.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code971.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code971.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code971.extra 4))⟩, Sum.inl 3)]

private theorem increasing971 : MostafaCompact.increasing (vertices971.toList.map (vertexKey code971)) = true := Eq.refl true

private theorem verticesChecked971 : (letI := codeOrder code971; vertexVector code971.Vertex) = vertices971 :=
  vertexVector_of_increasing code971 vertices971 increasing971

private theorem edgesChecked971 : ((orderedEdges code971) == edges971) = true := Eq.refl true

private theorem adjRaw971 : ((predecessorsFrom code971 vertices971 edges971).toList == adj971.toList) = true := Eq.refl true

private theorem adjChecked971 : (letI := codeOrder code971; indexedPredecessors code971.graph) = adj971 := by
  rw [← predecessorsFrom_eq, verticesChecked971, beq_iff_eq.mp edgesChecked971]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw971)

private theorem serial971 : serialCode code971 = [20, 288, 307, 560, 561] := Eq.refl [20, 288, 307, 560, 561]

private theorem decoded971 : decodeKey 4 [20, 288, 307, 560, 561] = some code971 := by
  rw [← serial971]
  exact decodeKey_serial code971 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 960).take 12 = [[19, 289, 306, 560, 562], [19, 289, 306, 561, 561], [19, 289, 307, 560, 561], [19, 290, 306, 560, 561], [20, 288, 304, 560, 564], [20, 288, 304, 561, 563], [20, 288, 304, 562, 562], [20, 288, 305, 560, 563], [20, 288, 305, 561, 562], [20, 288, 306, 560, 562], [20, 288, 306, 561, 561], [20, 288, 307, 560, 561]] :=
  Eq.refl [[19, 289, 306, 560, 562], [19, 289, 306, 561, 561], [19, 289, 307, 560, 561], [19, 290, 306, 560, 561], [20, 288, 304, 560, 564], [20, 288, 304, 561, 563], [20, 288, 304, 562, 562], [20, 288, 305, 560, 563], [20, 288, 305, 561, 562], [20, 288, 306, 560, 562], [20, 288, 306, 561, 561], [20, 288, 307, 560, 561]]

theorem slice960 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 960 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded960 (MostafaFinal.strict_of_compact code960 adj960 witness960
    scaled960 6 adjChecked960.symm bfs960 scores960 margin960)
  (scoresOn_cons decoded961 (MostafaFinal.strict_of_compact code961 adj961 witness961
    scaled961 2 adjChecked961.symm bfs961 scores961 margin961)
  (scoresOn_cons decoded962 (MostafaFinal.strict_of_compact code962 adj962 witness962
    scaled962 2 adjChecked962.symm bfs962 scores962 margin962)
  (scoresOn_cons decoded963 (MostafaFinal.strict_of_compact code963 adj963 witness963
    scaled963 2 adjChecked963.symm bfs963 scores963 margin963)
  (scoresOn_cons decoded964 (MostafaFinal.strict_of_compact code964 adj964 witness964
    scaled964 2 adjChecked964.symm bfs964 scores964 margin964)
  (scoresOn_cons decoded965 (MostafaFinal.strict_of_compact code965 adj965 witness965
    scaled965 6 adjChecked965.symm bfs965 scores965 margin965)
  (scoresOn_cons decoded966 (MostafaFinal.strict_of_compact code966 adj966 witness966
    scaled966 2 adjChecked966.symm bfs966 scores966 margin966)
  (scoresOn_cons decoded967 (MostafaFinal.strict_of_compact code967 adj967 witness967
    scaled967 2 adjChecked967.symm bfs967 scores967 margin967)
  (scoresOn_cons decoded968 (MostafaFinal.strict_of_compact code968 adj968 witness968
    scaled968 2 adjChecked968.symm bfs968 scores968 margin968)
  (scoresOn_cons decoded969 (MostafaFinal.strict_of_compact code969 adj969 witness969
    scaled969 2 adjChecked969.symm bfs969 scores969 margin969)
  (scoresOn_cons decoded970 (MostafaFinal.strict_of_compact code970 adj970 witness970
    scaled970 6 adjChecked970.symm bfs970 scores970 margin970)
  (scoresOn_cons decoded971 (MostafaFinal.strict_of_compact code971 adj971 witness971
    scaled971 2 adjChecked971.symm bfs971 scores971 margin971)
  (scoresOn_nil 4)))))))))))))

end Orbit4At960N12Extra
