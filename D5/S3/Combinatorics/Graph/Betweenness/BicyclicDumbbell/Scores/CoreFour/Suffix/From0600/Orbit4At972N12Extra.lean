/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At972N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 972 through 983. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At972N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code972 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 0, 2].get⟩

private def adj972 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 6, 10], [2, 4], [4, 8, 11], [3, 9], [2, 6], [2, 7], [4, 11], [6, 10]]

private def witness972 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (2, 2), (5, 1), (3, 2), (4, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (2, 2), (3, 2), (1, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1)]]

private def scaled972 : Vector Nat 12 := #v[0, 20, 62, 36, 20, 24, 20, 48, 24, 56, 2, 2]

private theorem bfs972 : bfsCheck 12 (adjData adj972) (witnessData witness972) = true := Eq.refl true

private theorem scores972 : scoresCheck 12 2 (witnessData witness972) scaled972.toList = true := Eq.refl true

private theorem margin972 : marginCheck 12 (adjData adj972) scaled972.toList = true := Eq.refl true

private def vertices972 : Vector code972.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code972.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code972.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code972.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code972.extra 4))⟩]

private def edges972 : List (code972.Vertex × code972.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code972.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code972.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code972.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code972.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code972.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code972.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code972.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code972.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code972.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code972.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code972.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code972.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code972.extra 4))⟩, Sum.inl 3)]

private theorem increasing972 : MostafaCompact.increasing (vertices972.toList.map (vertexKey code972)) = true := Eq.refl true

private theorem verticesChecked972 : (letI := codeOrder code972; vertexVector code972.Vertex) = vertices972 :=
  vertexVector_of_increasing code972 vertices972 increasing972

private theorem edgesChecked972 : ((orderedEdges code972) == edges972) = true := Eq.refl true

private theorem adjRaw972 : ((predecessorsFrom code972 vertices972 edges972).toList == adj972.toList) = true := Eq.refl true

private theorem adjChecked972 : (letI := codeOrder code972; indexedPredecessors code972.graph) = adj972 := by
  rw [← predecessorsFrom_eq, verticesChecked972, beq_iff_eq.mp edgesChecked972]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw972)

private theorem serial972 : serialCode code972 = [20, 289, 305, 560, 562] := Eq.refl [20, 289, 305, 560, 562]

private theorem decoded972 : decodeKey 4 [20, 289, 305, 560, 562] = some code972 := by
  rw [← serial972]
  exact decodeKey_serial code972 (by decide) (by decide +kernel)

private def code973 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 1, 1, 1].get⟩

private def adj973 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 10, 11], [2, 4], [8, 10, 11], [3, 9], [2, 6], [2, 7], [4, 6], [4, 6]]

private def witness973 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (7, 1), (3, 1), (6, 1), (4, 1), (8, 2), (8, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (6, 1), (2, 1), (5, 1), (3, 1), (7, 2), (7, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (5, 1), (1, 1), (4, 1), (2, 1), (6, 2), (6, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2), (4, 1), (3, 3), (3, 1), (1, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 3), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 2), (3, 3), (0, 1), (4, 1), (1, 1), (3, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (0, 1), (3, 1), (1, 1), (5, 2), (5, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 3), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (4, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (0, 1), (2, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (2, 2), (0, 1)]]

private def scaled973 : Vector Nat 12 := #v[0, 60, 190, 108, 55, 74, 55, 144, 74, 168, 7, 7]

private theorem bfs973 : bfsCheck 12 (adjData adj973) (witnessData witness973) = true := Eq.refl true

private theorem scores973 : scoresCheck 12 6 (witnessData witness973) scaled973.toList = true := Eq.refl true

private theorem margin973 : marginCheck 12 (adjData adj973) scaled973.toList = true := Eq.refl true

private def vertices973 : Vector code973.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code973.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code973.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code973.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code973.extra 4))⟩]

private def edges973 : List (code973.Vertex × code973.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code973.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code973.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code973.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code973.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code973.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code973.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code973.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code973.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code973.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code973.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code973.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code973.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code973.extra 4))⟩, Sum.inl 3)]

private theorem increasing973 : MostafaCompact.increasing (vertices973.toList.map (vertexKey code973)) = true := Eq.refl true

private theorem verticesChecked973 : (letI := codeOrder code973; vertexVector code973.Vertex) = vertices973 :=
  vertexVector_of_increasing code973 vertices973 increasing973

private theorem edgesChecked973 : ((orderedEdges code973) == edges973) = true := Eq.refl true

private theorem adjRaw973 : ((predecessorsFrom code973 vertices973 edges973).toList == adj973.toList) = true := Eq.refl true

private theorem adjChecked973 : (letI := codeOrder code973; indexedPredecessors code973.graph) = adj973 := by
  rw [← predecessorsFrom_eq, verticesChecked973, beq_iff_eq.mp edgesChecked973]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw973)

private theorem serial973 : serialCode code973 = [20, 289, 305, 561, 561] := Eq.refl [20, 289, 305, 561, 561]

private theorem decoded973 : decodeKey 4 [20, 289, 305, 561, 561] = some code973 := by
  rw [← serial973]
  exact decodeKey_serial code973 (by decide) (by decide +kernel)

private def code974 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 1, 2, 0, 1].get⟩

private def adj974 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 11], [2, 4], [4, 9, 11], [3, 10], [2, 9], [6, 8], [2, 7], [4, 6]]

private def witness974 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 2), (3, 1), (6, 1), (7, 1), (4, 1), (8, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 2), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 2), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (0, 1), (5, 2), (2, 1), (1, 1), (4, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 2), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 2), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (0, 1)]]

private def scaled974 : Vector Nat 12 := #v[0, 20, 64, 36, 23, 31, 8, 48, 19, 11, 56, 0]

private theorem bfs974 : bfsCheck 12 (adjData adj974) (witnessData witness974) = true := Eq.refl true

private theorem scores974 : scoresCheck 12 2 (witnessData witness974) scaled974.toList = true := Eq.refl true

private theorem margin974 : marginCheck 12 (adjData adj974) scaled974.toList = true := Eq.refl true

private def vertices974 : Vector code974.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code974.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code974.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code974.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code974.extra 4))⟩]

private def edges974 : List (code974.Vertex × code974.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code974.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code974.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code974.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code974.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code974.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code974.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code974.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code974.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code974.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code974.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code974.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code974.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code974.extra 4))⟩, Sum.inl 3)]

private theorem increasing974 : MostafaCompact.increasing (vertices974.toList.map (vertexKey code974)) = true := Eq.refl true

private theorem verticesChecked974 : (letI := codeOrder code974; vertexVector code974.Vertex) = vertices974 :=
  vertexVector_of_increasing code974 vertices974 increasing974

private theorem edgesChecked974 : ((orderedEdges code974) == edges974) = true := Eq.refl true

private theorem adjRaw974 : ((predecessorsFrom code974 vertices974 edges974).toList == adj974.toList) = true := Eq.refl true

private theorem adjChecked974 : (letI := codeOrder code974; indexedPredecessors code974.graph) = adj974 := by
  rw [← predecessorsFrom_eq, verticesChecked974, beq_iff_eq.mp edgesChecked974]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw974)

private theorem serial974 : serialCode code974 = [20, 289, 306, 560, 561] := Eq.refl [20, 289, 306, 560, 561]

private theorem decoded974 : decodeKey 4 [20, 289, 306, 560, 561] = some code974 := by
  rw [← serial974]
  exact decodeKey_serial code974 (by decide) (by decide +kernel)

private def code975 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 0, 3].get⟩

private def adj975 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 8], [1, 6], [2, 5, 9], [2, 4, 11], [3, 7], [6, 8], [2, 7], [4, 10], [9, 11], [5, 10]]

private def witness975 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (5, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (2, 1), (2, 1), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled975 : Vector Nat 12 := #v[0, 20, 60, 36, 23, 23, 48, 56, 60, 9, 2, 9]

private theorem bfs975 : bfsCheck 12 (adjData adj975) (witnessData witness975) = true := Eq.refl true

private theorem scores975 : scoresCheck 12 2 (witnessData witness975) scaled975.toList = true := Eq.refl true

private theorem margin975 : marginCheck 12 (adjData adj975) scaled975.toList = true := Eq.refl true

private def vertices975 : Vector code975.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code975.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code975.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code975.extra 4))⟩]

private def edges975 : List (code975.Vertex × code975.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code975.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code975.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code975.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code975.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code975.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code975.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code975.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code975.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code975.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code975.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code975.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code975.extra 4))⟩, Sum.inl 3)]

private theorem increasing975 : MostafaCompact.increasing (vertices975.toList.map (vertexKey code975)) = true := Eq.refl true

private theorem verticesChecked975 : (letI := codeOrder code975; vertexVector code975.Vertex) = vertices975 :=
  vertexVector_of_increasing code975 vertices975 increasing975

private theorem edgesChecked975 : ((orderedEdges code975) == edges975) = true := Eq.refl true

private theorem adjRaw975 : ((predecessorsFrom code975 vertices975 edges975).toList == adj975.toList) = true := Eq.refl true

private theorem adjChecked975 : (letI := codeOrder code975; indexedPredecessors code975.graph) = adj975 := by
  rw [← predecessorsFrom_eq, verticesChecked975, beq_iff_eq.mp edgesChecked975]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw975)

private theorem serial975 : serialCode code975 = [21, 288, 304, 560, 563] := Eq.refl [21, 288, 304, 560, 563]

private theorem decoded975 : decodeKey 4 [21, 288, 304, 560, 563] = some code975 := by
  rw [← serial975]
  exact decodeKey_serial code975 (by decide) (by decide +kernel)

private def code976 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 0, 1, 2].get⟩

private def adj976 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 9], [1, 6], [2, 8, 10], [2, 8, 11], [3, 7], [6, 9], [4, 5], [2, 7], [4, 11], [5, 10]]

private def witness976 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 2), (5, 1), (8, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 2), (4, 1), (7, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 2), (3, 1), (6, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 2), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (0, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 2), (2, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 2), (1, 1), (4, 1), (4, 1)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (1, 1), (5, 2), (4, 2), (0, 1), (3, 2), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 2), (0, 1), (3, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1)]]

private def scaled976 : Vector Nat 12 := #v[0, 20, 61, 36, 23, 23, 48, 56, 1, 60, 2, 2]

private theorem bfs976 : bfsCheck 12 (adjData adj976) (witnessData witness976) = true := Eq.refl true

private theorem scores976 : scoresCheck 12 2 (witnessData witness976) scaled976.toList = true := Eq.refl true

private theorem margin976 : marginCheck 12 (adjData adj976) scaled976.toList = true := Eq.refl true

private def vertices976 : Vector code976.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code976.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code976.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code976.extra 4))⟩]

private def edges976 : List (code976.Vertex × code976.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code976.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code976.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code976.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code976.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code976.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code976.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code976.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code976.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code976.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code976.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code976.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code976.extra 4))⟩, Sum.inl 3)]

private theorem increasing976 : MostafaCompact.increasing (vertices976.toList.map (vertexKey code976)) = true := Eq.refl true

private theorem verticesChecked976 : (letI := codeOrder code976; vertexVector code976.Vertex) = vertices976 :=
  vertexVector_of_increasing code976 vertices976 increasing976

private theorem edgesChecked976 : ((orderedEdges code976) == edges976) = true := Eq.refl true

private theorem adjRaw976 : ((predecessorsFrom code976 vertices976 edges976).toList == adj976.toList) = true := Eq.refl true

private theorem adjChecked976 : (letI := codeOrder code976; indexedPredecessors code976.graph) = adj976 := by
  rw [← predecessorsFrom_eq, verticesChecked976, beq_iff_eq.mp edgesChecked976]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw976)

private theorem serial976 : serialCode code976 = [21, 288, 304, 561, 562] := Eq.refl [21, 288, 304, 561, 562]

private theorem decoded976 : decodeKey 4 [21, 288, 304, 561, 562] = some code976 := by
  rw [← serial976]
  exact decodeKey_serial code976 (by decide) (by decide +kernel)

private def code977 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 0, 2].get⟩

private def adj977 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 9], [1, 6], [2, 5, 10], [4, 7, 11], [3, 8], [2, 5], [6, 9], [2, 8], [4, 11], [5, 10]]

private def witness977 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 2), (3, 1), (7, 1), (4, 1), (5, 1), (8, 1), (9, 3)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 2), (2, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 3)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 2), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 2), (1, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 3)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (0, 1), (5, 2), (1, 1), (4, 2), (3, 2), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 2), (0, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 3)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 3), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (1, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 3)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 2), (5, 1), (3, 3), (4, 1), (3, 1), (0, 1), (1, 1)], #v[(9, 3), (8, 3), (3, 3), (7, 3), (2, 2), (1, 1), (6, 3), (2, 1), (5, 3), (4, 3), (1, 1), (0, 1)]]

private def scaled977 : Vector Nat 12 := #v[0, 60, 185, 108, 98, 44, 144, 35, 168, 180, 17, 5]

private theorem bfs977 : bfsCheck 12 (adjData adj977) (witnessData witness977) = true := Eq.refl true

private theorem scores977 : scoresCheck 12 6 (witnessData witness977) scaled977.toList = true := Eq.refl true

private theorem margin977 : marginCheck 12 (adjData adj977) scaled977.toList = true := Eq.refl true

private def vertices977 : Vector code977.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code977.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code977.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code977.extra 4))⟩]

private def edges977 : List (code977.Vertex × code977.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code977.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code977.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code977.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code977.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code977.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code977.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code977.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code977.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code977.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code977.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code977.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code977.extra 4))⟩, Sum.inl 3)]

private theorem increasing977 : MostafaCompact.increasing (vertices977.toList.map (vertexKey code977)) = true := Eq.refl true

private theorem verticesChecked977 : (letI := codeOrder code977; vertexVector code977.Vertex) = vertices977 :=
  vertexVector_of_increasing code977 vertices977 increasing977

private theorem edgesChecked977 : ((orderedEdges code977) == edges977) = true := Eq.refl true

private theorem adjRaw977 : ((predecessorsFrom code977 vertices977 edges977).toList == adj977.toList) = true := Eq.refl true

private theorem adjChecked977 : (letI := codeOrder code977; indexedPredecessors code977.graph) = adj977 := by
  rw [← predecessorsFrom_eq, verticesChecked977, beq_iff_eq.mp edgesChecked977]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw977)

private theorem serial977 : serialCode code977 = [21, 288, 305, 560, 562] := Eq.refl [21, 288, 305, 560, 562]

private theorem decoded977 : decodeKey 4 [21, 288, 305, 560, 562] = some code977 := by
  rw [← serial977]
  exact decodeKey_serial code977 (by decide) (by decide +kernel)

private def code978 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 1, 1, 1].get⟩

private def adj978 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 9, 11], [7, 9, 11], [3, 8], [2, 5], [6, 10], [4, 5], [2, 8], [4, 5]]

private def witness978 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (8, 1), (5, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (7, 1), (4, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (6, 1), (3, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 2), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 2), (0, 1), (5, 1), (1, 1), (4, 1), (1, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (5, 1), (2, 1), (5, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (2, 2), (3, 1), (0, 1)]]

private def scaled978 : Vector Nat 12 := #v[0, 20, 62, 36, 29, 5, 48, 14, 56, 1, 60, 1]

private theorem bfs978 : bfsCheck 12 (adjData adj978) (witnessData witness978) = true := Eq.refl true

private theorem scores978 : scoresCheck 12 2 (witnessData witness978) scaled978.toList = true := Eq.refl true

private theorem margin978 : marginCheck 12 (adjData adj978) scaled978.toList = true := Eq.refl true

private def vertices978 : Vector code978.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code978.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code978.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code978.extra 4))⟩]

private def edges978 : List (code978.Vertex × code978.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code978.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code978.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code978.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code978.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code978.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code978.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code978.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code978.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code978.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code978.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code978.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code978.extra 4))⟩, Sum.inl 3)]

private theorem increasing978 : MostafaCompact.increasing (vertices978.toList.map (vertexKey code978)) = true := Eq.refl true

private theorem verticesChecked978 : (letI := codeOrder code978; vertexVector code978.Vertex) = vertices978 :=
  vertexVector_of_increasing code978 vertices978 increasing978

private theorem edgesChecked978 : ((orderedEdges code978) == edges978) = true := Eq.refl true

private theorem adjRaw978 : ((predecessorsFrom code978 vertices978 edges978).toList == adj978.toList) = true := Eq.refl true

private theorem adjChecked978 : (letI := codeOrder code978; indexedPredecessors code978.graph) = adj978 := by
  rw [← predecessorsFrom_eq, verticesChecked978, beq_iff_eq.mp edgesChecked978]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw978)

private theorem serial978 : serialCode code978 = [21, 288, 305, 561, 561] := Eq.refl [21, 288, 305, 561, 561]

private theorem decoded978 : decodeKey 4 [21, 288, 305, 561, 561] = some code978 := by
  rw [← serial978]
  exact decodeKey_serial code978 (by decide) (by decide +kernel)

private def code979 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 0, 2, 0, 1].get⟩

private def adj979 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 11], [4, 8, 11], [3, 9], [2, 8], [5, 7], [6, 10], [2, 9], [4, 5]]

private def witness979 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (8, 1), (4, 1), (5, 1), (8, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (7, 1), (3, 1), (4, 1), (7, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (6, 1), (2, 1), (3, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (5, 1), (1, 1), (2, 1), (5, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (3, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (1, 1), (5, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (0, 1), (1, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (3, 2), (2, 1), (4, 1), (3, 1), (0, 1)]]

private def scaled979 : Vector Nat 12 := #v[0, 20, 63, 36, 29, 5, 48, 14, 3, 56, 60, 0]

private theorem bfs979 : bfsCheck 12 (adjData adj979) (witnessData witness979) = true := Eq.refl true

private theorem scores979 : scoresCheck 12 2 (witnessData witness979) scaled979.toList = true := Eq.refl true

private theorem margin979 : marginCheck 12 (adjData adj979) scaled979.toList = true := Eq.refl true

private def vertices979 : Vector code979.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code979.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code979.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code979.extra 4))⟩]

private def edges979 : List (code979.Vertex × code979.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code979.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code979.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code979.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code979.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code979.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code979.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code979.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code979.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code979.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code979.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code979.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code979.extra 4))⟩, Sum.inl 3)]

private theorem increasing979 : MostafaCompact.increasing (vertices979.toList.map (vertexKey code979)) = true := Eq.refl true

private theorem verticesChecked979 : (letI := codeOrder code979; vertexVector code979.Vertex) = vertices979 :=
  vertexVector_of_increasing code979 vertices979 increasing979

private theorem edgesChecked979 : ((orderedEdges code979) == edges979) = true := Eq.refl true

private theorem adjRaw979 : ((predecessorsFrom code979 vertices979 edges979).toList == adj979.toList) = true := Eq.refl true

private theorem adjChecked979 : (letI := codeOrder code979; indexedPredecessors code979.graph) = adj979 := by
  rw [← predecessorsFrom_eq, verticesChecked979, beq_iff_eq.mp edgesChecked979]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw979)

private theorem serial979 : serialCode code979 = [21, 288, 306, 560, 561] := Eq.refl [21, 288, 306, 560, 561]

private theorem decoded979 : decodeKey 4 [21, 288, 306, 560, 561] = some code979 := by
  rw [← serial979]
  exact decodeKey_serial code979 (by decide) (by decide +kernel)

private def code980 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[5, 1, 1, 0, 1].get⟩

private def adj980 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 11], [2, 4], [4, 8, 11], [3, 9], [2, 6], [7, 10], [2, 9], [4, 6]]

private def witness980 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (8, 1), (7, 1), (8, 1), (3, 1), (7, 1), (4, 1), (5, 1), (9, 2)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (7, 1), (6, 1), (7, 1), (2, 1), (6, 1), (3, 1), (4, 1), (8, 2)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 2)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (6, 1), (5, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 1), (7, 2)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (0, 1), (1, 1), (1, 1), (5, 1), (2, 1), (4, 1), (3, 1), (1, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (4, 1), (3, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (6, 2)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (2, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2)], #v[(9, 2), (8, 2), (3, 2), (7, 2), (1, 1), (2, 1), (1, 1), (6, 2), (2, 1), (5, 2), (4, 2), (0, 1)]]

private def scaled980 : Vector Nat 12 := #v[0, 20, 62, 36, 11, 21, 11, 48, 21, 56, 60, 0]

private theorem bfs980 : bfsCheck 12 (adjData adj980) (witnessData witness980) = true := Eq.refl true

private theorem scores980 : scoresCheck 12 2 (witnessData witness980) scaled980.toList = true := Eq.refl true

private theorem margin980 : marginCheck 12 (adjData adj980) scaled980.toList = true := Eq.refl true

private def vertices980 : Vector code980.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code980.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code980.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code980.extra 4))⟩]

private def edges980 : List (code980.Vertex × code980.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code980.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code980.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code980.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code980.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code980.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code980.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code980.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code980.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code980.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code980.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code980.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code980.extra 4))⟩, Sum.inl 3)]

private theorem increasing980 : MostafaCompact.increasing (vertices980.toList.map (vertexKey code980)) = true := Eq.refl true

private theorem verticesChecked980 : (letI := codeOrder code980; vertexVector code980.Vertex) = vertices980 :=
  vertexVector_of_increasing code980 vertices980 increasing980

private theorem edgesChecked980 : ((orderedEdges code980) == edges980) = true := Eq.refl true

private theorem adjRaw980 : ((predecessorsFrom code980 vertices980 edges980).toList == adj980.toList) = true := Eq.refl true

private theorem adjChecked980 : (letI := codeOrder code980; indexedPredecessors code980.graph) = adj980 := by
  rw [← predecessorsFrom_eq, verticesChecked980, beq_iff_eq.mp edgesChecked980]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw980)

private theorem serial980 : serialCode code980 = [21, 289, 305, 560, 561] := Eq.refl [21, 289, 305, 560, 561]

private theorem decoded980 : decodeKey 4 [21, 289, 305, 560, 561] = some code980 := by
  rw [← serial980]
  exact decodeKey_serial code980 (by decide) (by decide +kernel)

private def code981 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 0, 2].get⟩

private def adj981 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 11], [1, 6], [2, 5, 9], [2, 4, 10], [3, 7], [6, 8], [7, 11], [4, 10], [5, 9], [2, 8]]

private def witness981 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (5, 1), (9, 1), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (4, 1), (8, 1), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (3, 1), (7, 1), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (4, 1), (3, 1), (1, 1), (2, 2), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (1, 1), (0, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (2, 1), (6, 1), (6, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (5, 1), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (2, 2), (6, 1), (5, 1), (4, 1), (0, 1), (1, 1), (3, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (2, 2), (1, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1)]]

private def scaled981 : Vector Nat 12 := #v[0, 20, 56, 36, 17, 17, 48, 56, 60, 1, 1, 60]

private theorem bfs981 : bfsCheck 12 (adjData adj981) (witnessData witness981) = true := Eq.refl true

private theorem scores981 : scoresCheck 12 2 (witnessData witness981) scaled981.toList = true := Eq.refl true

private theorem margin981 : marginCheck 12 (adjData adj981) scaled981.toList = true := Eq.refl true

private def vertices981 : Vector code981.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code981.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code981.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code981.extra 0))⟩]

private def edges981 : List (code981.Vertex × code981.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code981.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code981.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code981.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code981.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code981.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code981.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code981.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code981.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code981.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code981.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code981.extra 4))⟩, Sum.inl 3)]

private theorem increasing981 : MostafaCompact.increasing (vertices981.toList.map (vertexKey code981)) = true := Eq.refl true

private theorem verticesChecked981 : (letI := codeOrder code981; vertexVector code981.Vertex) = vertices981 :=
  vertexVector_of_increasing code981 vertices981 increasing981

private theorem edgesChecked981 : ((orderedEdges code981) == edges981) = true := Eq.refl true

private theorem adjRaw981 : ((predecessorsFrom code981 vertices981 edges981).toList == adj981.toList) = true := Eq.refl true

private theorem adjChecked981 : (letI := codeOrder code981; indexedPredecessors code981.graph) = adj981 := by
  rw [← predecessorsFrom_eq, verticesChecked981, beq_iff_eq.mp edgesChecked981]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw981)

private theorem serial981 : serialCode code981 = [22, 288, 304, 560, 562] := Eq.refl [22, 288, 304, 560, 562]

private theorem decoded981 : decodeKey 4 [22, 288, 304, 560, 562] = some code981 := by
  rw [← serial981]
  exact decodeKey_serial code981 (by decide) (by decide +kernel)

private def code982 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 0, 1, 1].get⟩

private def adj982 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 5, 11], [1, 6], [2, 8, 10], [2, 8, 10], [3, 7], [6, 9], [4, 5], [7, 11], [4, 5], [2, 9]]

private def witness982 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (8, 1), (3, 1), (4, 1), (9, 2), (5, 1), (9, 2), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (7, 1), (2, 1), (3, 1), (8, 2), (4, 1), (8, 2), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (1, 1), (4, 1), (3, 1), (2, 2), (2, 1), (2, 2), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (6, 1), (1, 1), (2, 1), (7, 2), (3, 1), (7, 2), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (2, 3), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 3), (0, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (5, 1), (0, 1), (1, 1), (6, 2), (2, 1), (6, 2), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (5, 2), (1, 1), (5, 2), (2, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (1, 1), (6, 2), (5, 2), (0, 1), (4, 2), (2, 2), (3, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (4, 2), (0, 1), (4, 2), (1, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (1, 1), (6, 2), (5, 2), (2, 2), (4, 2), (0, 1), (3, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (3, 2), (0, 1)]]

private def scaled982 : Vector Nat 12 := #v[0, 60, 170, 108, 51, 51, 144, 168, 2, 180, 2, 180]

private theorem bfs982 : bfsCheck 12 (adjData adj982) (witnessData witness982) = true := Eq.refl true

private theorem scores982 : scoresCheck 12 6 (witnessData witness982) scaled982.toList = true := Eq.refl true

private theorem margin982 : marginCheck 12 (adjData adj982) scaled982.toList = true := Eq.refl true

private def vertices982 : Vector code982.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code982.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code982.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code982.extra 0))⟩]

private def edges982 : List (code982.Vertex × code982.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code982.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code982.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code982.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code982.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code982.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code982.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code982.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code982.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code982.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code982.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code982.extra 4))⟩, Sum.inl 3)]

private theorem increasing982 : MostafaCompact.increasing (vertices982.toList.map (vertexKey code982)) = true := Eq.refl true

private theorem verticesChecked982 : (letI := codeOrder code982; vertexVector code982.Vertex) = vertices982 :=
  vertexVector_of_increasing code982 vertices982 increasing982

private theorem edgesChecked982 : ((orderedEdges code982) == edges982) = true := Eq.refl true

private theorem adjRaw982 : ((predecessorsFrom code982 vertices982 edges982).toList == adj982.toList) = true := Eq.refl true

private theorem adjChecked982 : (letI := codeOrder code982; indexedPredecessors code982.graph) = adj982 := by
  rw [← predecessorsFrom_eq, verticesChecked982, beq_iff_eq.mp edgesChecked982]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw982)

private theorem serial982 : serialCode code982 = [22, 288, 304, 561, 561] := Eq.refl [22, 288, 304, 561, 561]

private theorem decoded982 : decodeKey 4 [22, 288, 304, 561, 561] = some code982 := by
  rw [← serial982]
  exact decodeKey_serial code982 (by decide) (by decide +kernel)

private def code983 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[6, 0, 1, 0, 1].get⟩

private def adj983 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [4, 7, 11], [1, 6], [2, 5, 10], [4, 7, 10], [3, 8], [2, 5], [6, 9], [8, 11], [4, 5], [2, 9]]

private def witness983 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (7, 1), (2, 1), (8, 1), (9, 2), (3, 1), (8, 1), (4, 1), (5, 1), (9, 1), (6, 1)], #v[(1, 1), (0, 1), (6, 1), (1, 1), (7, 1), (8, 2), (2, 1), (7, 1), (3, 1), (4, 1), (8, 1), (5, 1)], #v[(7, 1), (6, 1), (0, 1), (5, 1), (1, 1), (2, 2), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (5, 1), (0, 1), (6, 1), (7, 2), (1, 1), (6, 1), (2, 1), (3, 1), (7, 1), (4, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (0, 1), (1, 1), (5, 1), (2, 2), (4, 1), (3, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (2, 2), (7, 2), (1, 1), (0, 1), (6, 2), (1, 1), (5, 2), (4, 2), (1, 1), (3, 2)], #v[(3, 1), (2, 1), (4, 1), (1, 1), (5, 1), (6, 2), (0, 1), (5, 1), (1, 1), (2, 1), (6, 1), (3, 1)], #v[(8, 1), (7, 1), (1, 1), (6, 1), (2, 2), (1, 1), (5, 1), (0, 1), (4, 1), (3, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (4, 1), (5, 2), (1, 1), (4, 1), (0, 1), (1, 1), (5, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (1, 1), (0, 1), (4, 1), (1, 1)], #v[(9, 1), (8, 1), (2, 1), (7, 1), (1, 1), (1, 1), (6, 1), (2, 1), (5, 1), (4, 1), (0, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (3, 2), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1)]]

private def scaled983 : Vector Nat 12 := #v[0, 20, 57, 36, 24, 3, 48, 8, 56, 60, 0, 60]

private theorem bfs983 : bfsCheck 12 (adjData adj983) (witnessData witness983) = true := Eq.refl true

private theorem scores983 : scoresCheck 12 2 (witnessData witness983) scaled983.toList = true := Eq.refl true

private theorem margin983 : marginCheck 12 (adjData adj983) scaled983.toList = true := Eq.refl true

private def vertices983 : Vector code983.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code983.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code983.extra 4))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code983.extra 0))⟩]

private def edges983 : List (code983.Vertex × code983.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code983.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code983.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code983.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code983.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code983.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code983.extra 0))⟩), (Sum.inr ⟨0, (⟨5, by decide⟩ : Fin (code983.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code983.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code983.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code983.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code983.extra 4))⟩, Sum.inl 3)]

private theorem increasing983 : MostafaCompact.increasing (vertices983.toList.map (vertexKey code983)) = true := Eq.refl true

private theorem verticesChecked983 : (letI := codeOrder code983; vertexVector code983.Vertex) = vertices983 :=
  vertexVector_of_increasing code983 vertices983 increasing983

private theorem edgesChecked983 : ((orderedEdges code983) == edges983) = true := Eq.refl true

private theorem adjRaw983 : ((predecessorsFrom code983 vertices983 edges983).toList == adj983.toList) = true := Eq.refl true

private theorem adjChecked983 : (letI := codeOrder code983; indexedPredecessors code983.graph) = adj983 := by
  rw [← predecessorsFrom_eq, verticesChecked983, beq_iff_eq.mp edgesChecked983]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw983)

private theorem serial983 : serialCode code983 = [22, 288, 305, 560, 561] := Eq.refl [22, 288, 305, 560, 561]

private theorem decoded983 : decodeKey 4 [22, 288, 305, 560, 561] = some code983 := by
  rw [← serial983]
  exact decodeKey_serial code983 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 972).take 12 = [[20, 289, 305, 560, 562], [20, 289, 305, 561, 561], [20, 289, 306, 560, 561], [21, 288, 304, 560, 563], [21, 288, 304, 561, 562], [21, 288, 305, 560, 562], [21, 288, 305, 561, 561], [21, 288, 306, 560, 561], [21, 289, 305, 560, 561], [22, 288, 304, 560, 562], [22, 288, 304, 561, 561], [22, 288, 305, 560, 561]] :=
  Eq.refl [[20, 289, 305, 560, 562], [20, 289, 305, 561, 561], [20, 289, 306, 560, 561], [21, 288, 304, 560, 563], [21, 288, 304, 561, 562], [21, 288, 305, 560, 562], [21, 288, 305, 561, 561], [21, 288, 306, 560, 561], [21, 289, 305, 560, 561], [22, 288, 304, 560, 562], [22, 288, 304, 561, 561], [22, 288, 305, 560, 561]]

theorem slice972 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 972 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded972 (MostafaFinal.strict_of_compact code972 adj972 witness972
    scaled972 2 adjChecked972.symm bfs972 scores972 margin972)
  (scoresOn_cons decoded973 (MostafaFinal.strict_of_compact code973 adj973 witness973
    scaled973 6 adjChecked973.symm bfs973 scores973 margin973)
  (scoresOn_cons decoded974 (MostafaFinal.strict_of_compact code974 adj974 witness974
    scaled974 2 adjChecked974.symm bfs974 scores974 margin974)
  (scoresOn_cons decoded975 (MostafaFinal.strict_of_compact code975 adj975 witness975
    scaled975 2 adjChecked975.symm bfs975 scores975 margin975)
  (scoresOn_cons decoded976 (MostafaFinal.strict_of_compact code976 adj976 witness976
    scaled976 2 adjChecked976.symm bfs976 scores976 margin976)
  (scoresOn_cons decoded977 (MostafaFinal.strict_of_compact code977 adj977 witness977
    scaled977 6 adjChecked977.symm bfs977 scores977 margin977)
  (scoresOn_cons decoded978 (MostafaFinal.strict_of_compact code978 adj978 witness978
    scaled978 2 adjChecked978.symm bfs978 scores978 margin978)
  (scoresOn_cons decoded979 (MostafaFinal.strict_of_compact code979 adj979 witness979
    scaled979 2 adjChecked979.symm bfs979 scores979 margin979)
  (scoresOn_cons decoded980 (MostafaFinal.strict_of_compact code980 adj980 witness980
    scaled980 2 adjChecked980.symm bfs980 scores980 margin980)
  (scoresOn_cons decoded981 (MostafaFinal.strict_of_compact code981 adj981 witness981
    scaled981 2 adjChecked981.symm bfs981 scores981 margin981)
  (scoresOn_cons decoded982 (MostafaFinal.strict_of_compact code982 adj982 witness982
    scaled982 6 adjChecked982.symm bfs982 scores982 margin982)
  (scoresOn_cons decoded983 (MostafaFinal.strict_of_compact code983 adj983 witness983
    scaled983 2 adjChecked983.symm bfs983 scores983 margin983)
  (scoresOn_nil 4)))))))))))))

end Orbit4At972N12Extra
