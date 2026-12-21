/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At924N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 924 through 935. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At924N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code924 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 3, 3].get⟩

private def adj924 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 9], [2, 8, 11], [4, 7], [6, 8], [5, 7], [4, 10], [9, 11], [5, 10]]

private def witness924 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1), (5, 1), (6, 2), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (4, 3), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (3, 1), (4, 3), (0, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (4, 3), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled924 : Vector Nat 12 := #v[0, 60, 166, 108, 107, 107, 32, 16, 32, 32, 16, 32]

private theorem bfs924 : bfsCheck 12 (adjData adj924) (witnessData witness924) = true := Eq.refl true

private theorem scores924 : scoresCheck 12 6 (witnessData witness924) scaled924.toList = true := Eq.refl true

private theorem margin924 : marginCheck 12 (adjData adj924) scaled924.toList = true := Eq.refl true

private def vertices924 : Vector code924.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code924.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code924.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code924.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code924.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code924.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code924.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code924.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code924.extra 4))⟩]

private def edges924 : List (code924.Vertex × code924.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code924.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code924.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code924.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code924.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code924.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code924.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code924.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code924.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code924.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code924.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code924.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code924.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code924.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code924.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code924.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code924.extra 4))⟩, Sum.inl 3)]

private theorem increasing924 : MostafaCompact.increasing (vertices924.toList.map (vertexKey code924)) = true := Eq.refl true

private theorem verticesChecked924 : (letI := codeOrder code924; vertexVector code924.Vertex) = vertices924 :=
  vertexVector_of_increasing code924 vertices924 increasing924

private theorem edgesChecked924 : ((orderedEdges code924) == edges924) = true := Eq.refl true

private theorem adjRaw924 : ((predecessorsFrom code924 vertices924 edges924).toList == adj924.toList) = true := Eq.refl true

private theorem adjChecked924 : (letI := codeOrder code924; indexedPredecessors code924.graph) = adj924 := by
  rw [← predecessorsFrom_eq, verticesChecked924, beq_iff_eq.mp edgesChecked924]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw924)

private theorem serial924 : serialCode code924 = [18, 288, 304, 563, 563] := Eq.refl [18, 288, 304, 563, 563]

private theorem decoded924 : decodeKey 4 [18, 288, 304, 563, 563] = some code924 := by
  rw [← serial924]
  exact decodeKey_serial code924 (by decide) (by decide +kernel)

private def code925 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 0, 5].get⟩

private def adj925 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 6, 11], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness925 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled925 : Vector Nat 12 := #v[0, 20, 51, 36, 46, 31, 12, 24, 14, 6, 8, 18]

private theorem bfs925 : bfsCheck 12 (adjData adj925) (witnessData witness925) = true := Eq.refl true

private theorem scores925 : scoresCheck 12 2 (witnessData witness925) scaled925.toList = true := Eq.refl true

private theorem margin925 : marginCheck 12 (adjData adj925) scaled925.toList = true := Eq.refl true

private def vertices925 : Vector code925.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code925.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code925.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code925.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code925.extra 4))⟩]

private def edges925 : List (code925.Vertex × code925.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code925.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code925.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code925.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code925.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code925.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code925.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code925.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code925.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code925.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code925.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code925.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code925.extra 4))⟩, Sum.inl 3)]

private theorem increasing925 : MostafaCompact.increasing (vertices925.toList.map (vertexKey code925)) = true := Eq.refl true

private theorem verticesChecked925 : (letI := codeOrder code925; vertexVector code925.Vertex) = vertices925 :=
  vertexVector_of_increasing code925 vertices925 increasing925

private theorem edgesChecked925 : ((orderedEdges code925) == edges925) = true := Eq.refl true

private theorem adjRaw925 : ((predecessorsFrom code925 vertices925 edges925).toList == adj925.toList) = true := Eq.refl true

private theorem adjChecked925 : (letI := codeOrder code925; indexedPredecessors code925.graph) = adj925 := by
  rw [← predecessorsFrom_eq, verticesChecked925, beq_iff_eq.mp edgesChecked925]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw925)

private theorem serial925 : serialCode code925 = [18, 288, 305, 560, 565] := Eq.refl [18, 288, 305, 560, 565]

private theorem decoded925 : decodeKey 4 [18, 288, 305, 560, 565] = some code925 := by
  rw [← serial925]
  exact decodeKey_serial code925 (by decide) (by decide +kernel)

private def code926 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 1, 4].get⟩

private def adj926 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [6, 7, 11], [2, 5], [4, 5], [4, 9], [8, 10], [9, 11], [5, 10]]

private def witness926 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled926 : Vector Nat 12 := #v[0, 20, 53, 36, 37, 25, 20, 6, 19, 10, 7, 13]

private theorem bfs926 : bfsCheck 12 (adjData adj926) (witnessData witness926) = true := Eq.refl true

private theorem scores926 : scoresCheck 12 2 (witnessData witness926) scaled926.toList = true := Eq.refl true

private theorem margin926 : marginCheck 12 (adjData adj926) scaled926.toList = true := Eq.refl true

private def vertices926 : Vector code926.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code926.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code926.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code926.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code926.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code926.extra 4))⟩]

private def edges926 : List (code926.Vertex × code926.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code926.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code926.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code926.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code926.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code926.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code926.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code926.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code926.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code926.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code926.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code926.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code926.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code926.extra 4))⟩, Sum.inl 3)]

private theorem increasing926 : MostafaCompact.increasing (vertices926.toList.map (vertexKey code926)) = true := Eq.refl true

private theorem verticesChecked926 : (letI := codeOrder code926; vertexVector code926.Vertex) = vertices926 :=
  vertexVector_of_increasing code926 vertices926 increasing926

private theorem edgesChecked926 : ((orderedEdges code926) == edges926) = true := Eq.refl true

private theorem adjRaw926 : ((predecessorsFrom code926 vertices926 edges926).toList == adj926.toList) = true := Eq.refl true

private theorem adjChecked926 : (letI := codeOrder code926; indexedPredecessors code926.graph) = adj926 := by
  rw [← predecessorsFrom_eq, verticesChecked926, beq_iff_eq.mp edgesChecked926]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw926)

private theorem serial926 : serialCode code926 = [18, 288, 305, 561, 564] := Eq.refl [18, 288, 305, 561, 564]

private theorem decoded926 : decodeKey 4 [18, 288, 305, 561, 564] = some code926 := by
  rw [← serial926]
  exact decodeKey_serial code926 (by decide) (by decide +kernel)

private def code927 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 1, 2, 3].get⟩

private def adj927 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 9], [6, 8, 11], [2, 5], [4, 8], [5, 7], [4, 10], [9, 11], [5, 10]]

private def witness927 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled927 : Vector Nat 12 := #v[0, 20, 54, 36, 37, 25, 21, 9, 6, 14, 6, 8]

private theorem bfs927 : bfsCheck 12 (adjData adj927) (witnessData witness927) = true := Eq.refl true

private theorem scores927 : scoresCheck 12 2 (witnessData witness927) scaled927.toList = true := Eq.refl true

private theorem margin927 : marginCheck 12 (adjData adj927) scaled927.toList = true := Eq.refl true

private def vertices927 : Vector code927.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code927.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code927.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code927.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code927.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code927.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code927.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code927.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code927.extra 4))⟩]

private def edges927 : List (code927.Vertex × code927.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code927.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code927.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code927.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code927.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code927.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code927.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code927.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code927.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code927.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code927.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code927.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code927.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code927.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code927.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code927.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code927.extra 4))⟩, Sum.inl 3)]

private theorem increasing927 : MostafaCompact.increasing (vertices927.toList.map (vertexKey code927)) = true := Eq.refl true

private theorem verticesChecked927 : (letI := codeOrder code927; vertexVector code927.Vertex) = vertices927 :=
  vertexVector_of_increasing code927 vertices927 increasing927

private theorem edgesChecked927 : ((orderedEdges code927) == edges927) = true := Eq.refl true

private theorem adjRaw927 : ((predecessorsFrom code927 vertices927 edges927).toList == adj927.toList) = true := Eq.refl true

private theorem adjChecked927 : (letI := codeOrder code927; indexedPredecessors code927.graph) = adj927 := by
  rw [← predecessorsFrom_eq, verticesChecked927, beq_iff_eq.mp edgesChecked927]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw927)

private theorem serial927 : serialCode code927 = [18, 288, 305, 562, 563] := Eq.refl [18, 288, 305, 562, 563]

private theorem decoded927 : decodeKey 4 [18, 288, 305, 562, 563] = some code927 := by
  rw [← serial927]
  exact decodeKey_serial code927 (by decide) (by decide +kernel)

private def code928 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 0, 4].get⟩

private def adj928 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 8], [4, 7, 11], [2, 7], [5, 6], [4, 9], [8, 10], [9, 11], [5, 10]]

private def witness928 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 2), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 2), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled928 : Vector Nat 12 := #v[0, 20, 54, 36, 51, 30, 8, 6, 19, 8, 5, 13]

private theorem bfs928 : bfsCheck 12 (adjData adj928) (witnessData witness928) = true := Eq.refl true

private theorem scores928 : scoresCheck 12 2 (witnessData witness928) scaled928.toList = true := Eq.refl true

private theorem margin928 : marginCheck 12 (adjData adj928) scaled928.toList = true := Eq.refl true

private def vertices928 : Vector code928.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code928.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code928.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code928.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code928.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code928.extra 4))⟩]

private def edges928 : List (code928.Vertex × code928.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code928.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code928.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code928.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code928.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code928.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code928.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code928.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code928.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code928.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code928.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code928.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code928.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code928.extra 4))⟩, Sum.inl 3)]

private theorem increasing928 : MostafaCompact.increasing (vertices928.toList.map (vertexKey code928)) = true := Eq.refl true

private theorem verticesChecked928 : (letI := codeOrder code928; vertexVector code928.Vertex) = vertices928 :=
  vertexVector_of_increasing code928 vertices928 increasing928

private theorem edgesChecked928 : ((orderedEdges code928) == edges928) = true := Eq.refl true

private theorem adjRaw928 : ((predecessorsFrom code928 vertices928 edges928).toList == adj928.toList) = true := Eq.refl true

private theorem adjChecked928 : (letI := codeOrder code928; indexedPredecessors code928.graph) = adj928 := by
  rw [← predecessorsFrom_eq, verticesChecked928, beq_iff_eq.mp edgesChecked928]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw928)

private theorem serial928 : serialCode code928 = [18, 288, 306, 560, 564] := Eq.refl [18, 288, 306, 560, 564]

private theorem decoded928 : decodeKey 4 [18, 288, 306, 560, 564] = some code928 := by
  rw [← serial928]
  exact decodeKey_serial code928 (by decide) (by decide +kernel)

private def code929 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 1, 3].get⟩

private def adj929 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [7, 8, 11], [2, 7], [5, 6], [4, 5], [4, 10], [9, 11], [5, 10]]

private def witness929 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (6, 3)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 3), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (3, 1), (4, 3), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (4, 3), (5, 3), (3, 2), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled929 : Vector Nat 12 := #v[0, 60, 167, 108, 128, 65, 49, 38, 37, 47, 22, 23]

private theorem bfs929 : bfsCheck 12 (adjData adj929) (witnessData witness929) = true := Eq.refl true

private theorem scores929 : scoresCheck 12 6 (witnessData witness929) scaled929.toList = true := Eq.refl true

private theorem margin929 : marginCheck 12 (adjData adj929) scaled929.toList = true := Eq.refl true

private def vertices929 : Vector code929.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code929.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code929.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code929.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code929.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code929.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code929.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code929.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code929.extra 4))⟩]

private def edges929 : List (code929.Vertex × code929.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code929.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code929.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code929.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code929.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code929.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code929.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code929.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code929.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code929.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code929.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code929.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code929.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code929.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code929.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code929.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code929.extra 4))⟩, Sum.inl 3)]

private theorem increasing929 : MostafaCompact.increasing (vertices929.toList.map (vertexKey code929)) = true := Eq.refl true

private theorem verticesChecked929 : (letI := codeOrder code929; vertexVector code929.Vertex) = vertices929 :=
  vertexVector_of_increasing code929 vertices929 increasing929

private theorem edgesChecked929 : ((orderedEdges code929) == edges929) = true := Eq.refl true

private theorem adjRaw929 : ((predecessorsFrom code929 vertices929 edges929).toList == adj929.toList) = true := Eq.refl true

private theorem adjChecked929 : (letI := codeOrder code929; indexedPredecessors code929.graph) = adj929 := by
  rw [← predecessorsFrom_eq, verticesChecked929, beq_iff_eq.mp edgesChecked929]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw929)

private theorem serial929 : serialCode code929 = [18, 288, 306, 561, 563] := Eq.refl [18, 288, 306, 561, 563]

private theorem decoded929 : decodeKey 4 [18, 288, 306, 561, 563] = some code929 := by
  rw [← serial929]
  exact decodeKey_serial code929 (by decide) (by decide +kernel)

private def code930 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 2, 2].get⟩

private def adj930 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 10], [7, 9, 11], [2, 7], [5, 6], [4, 9], [5, 8], [4, 11], [5, 10]]

private def witness930 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (5, 1), (6, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (4, 1), (5, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled930 : Vector Nat 12 := #v[0, 20, 56, 36, 40, 16, 18, 14, 12, 6, 12, 6]

private theorem bfs930 : bfsCheck 12 (adjData adj930) (witnessData witness930) = true := Eq.refl true

private theorem scores930 : scoresCheck 12 2 (witnessData witness930) scaled930.toList = true := Eq.refl true

private theorem margin930 : marginCheck 12 (adjData adj930) scaled930.toList = true := Eq.refl true

private def vertices930 : Vector code930.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code930.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code930.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code930.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code930.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code930.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code930.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code930.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code930.extra 4))⟩]

private def edges930 : List (code930.Vertex × code930.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code930.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code930.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code930.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code930.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code930.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code930.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code930.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code930.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code930.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code930.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code930.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code930.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code930.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code930.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code930.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code930.extra 4))⟩, Sum.inl 3)]

private theorem increasing930 : MostafaCompact.increasing (vertices930.toList.map (vertexKey code930)) = true := Eq.refl true

private theorem verticesChecked930 : (letI := codeOrder code930; vertexVector code930.Vertex) = vertices930 :=
  vertexVector_of_increasing code930 vertices930 increasing930

private theorem edgesChecked930 : ((orderedEdges code930) == edges930) = true := Eq.refl true

private theorem adjRaw930 : ((predecessorsFrom code930 vertices930 edges930).toList == adj930.toList) = true := Eq.refl true

private theorem adjChecked930 : (letI := codeOrder code930; indexedPredecessors code930.graph) = adj930 := by
  rw [← predecessorsFrom_eq, verticesChecked930, beq_iff_eq.mp edgesChecked930]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw930)

private theorem serial930 : serialCode code930 = [18, 288, 306, 562, 562] := Eq.refl [18, 288, 306, 562, 562]

private theorem decoded930 : decodeKey 4 [18, 288, 306, 562, 562] = some code930 := by
  rw [← serial930]
  exact decodeKey_serial code930 (by decide) (by decide +kernel)

private def code931 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 0, 3].get⟩

private def adj931 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 8, 11], [2, 7], [6, 8], [5, 7], [4, 10], [9, 11], [5, 10]]

private def witness931 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled931 : Vector Nat 12 := #v[0, 20, 58, 36, 48, 30, 14, 8, 10, 12, 2, 6]

private theorem bfs931 : bfsCheck 12 (adjData adj931) (witnessData witness931) = true := Eq.refl true

private theorem scores931 : scoresCheck 12 2 (witnessData witness931) scaled931.toList = true := Eq.refl true

private theorem margin931 : marginCheck 12 (adjData adj931) scaled931.toList = true := Eq.refl true

private def vertices931 : Vector code931.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code931.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code931.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code931.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code931.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code931.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code931.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code931.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code931.extra 4))⟩]

private def edges931 : List (code931.Vertex × code931.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code931.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code931.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code931.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code931.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code931.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code931.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code931.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code931.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code931.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code931.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code931.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code931.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code931.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code931.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code931.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code931.extra 4))⟩, Sum.inl 3)]

private theorem increasing931 : MostafaCompact.increasing (vertices931.toList.map (vertexKey code931)) = true := Eq.refl true

private theorem verticesChecked931 : (letI := codeOrder code931; vertexVector code931.Vertex) = vertices931 :=
  vertexVector_of_increasing code931 vertices931 increasing931

private theorem edgesChecked931 : ((orderedEdges code931) == edges931) = true := Eq.refl true

private theorem adjRaw931 : ((predecessorsFrom code931 vertices931 edges931).toList == adj931.toList) = true := Eq.refl true

private theorem adjChecked931 : (letI := codeOrder code931; indexedPredecessors code931.graph) = adj931 := by
  rw [← predecessorsFrom_eq, verticesChecked931, beq_iff_eq.mp edgesChecked931]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw931)

private theorem serial931 : serialCode code931 = [18, 288, 307, 560, 563] := Eq.refl [18, 288, 307, 560, 563]

private theorem decoded931 : decodeKey 4 [18, 288, 307, 560, 563] = some code931 := by
  rw [← serial931]
  exact decodeKey_serial code931 (by decide) (by decide +kernel)

private def code932 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 1, 2].get⟩

private def adj932 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 10], [8, 9, 11], [2, 7], [6, 8], [5, 7], [4, 5], [4, 11], [5, 10]]

private def witness932 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled932 : Vector Nat 12 := #v[0, 20, 58, 36, 40, 16, 19, 13, 10, 12, 11, 5]

private theorem bfs932 : bfsCheck 12 (adjData adj932) (witnessData witness932) = true := Eq.refl true

private theorem scores932 : scoresCheck 12 2 (witnessData witness932) scaled932.toList = true := Eq.refl true

private theorem margin932 : marginCheck 12 (adjData adj932) scaled932.toList = true := Eq.refl true

private def vertices932 : Vector code932.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code932.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code932.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code932.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code932.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code932.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code932.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code932.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code932.extra 4))⟩]

private def edges932 : List (code932.Vertex × code932.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code932.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code932.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code932.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code932.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code932.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code932.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code932.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code932.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code932.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code932.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code932.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code932.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code932.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code932.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code932.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code932.extra 4))⟩, Sum.inl 3)]

private theorem increasing932 : MostafaCompact.increasing (vertices932.toList.map (vertexKey code932)) = true := Eq.refl true

private theorem verticesChecked932 : (letI := codeOrder code932; vertexVector code932.Vertex) = vertices932 :=
  vertexVector_of_increasing code932 vertices932 increasing932

private theorem edgesChecked932 : ((orderedEdges code932) == edges932) = true := Eq.refl true

private theorem adjRaw932 : ((predecessorsFrom code932 vertices932 edges932).toList == adj932.toList) = true := Eq.refl true

private theorem adjChecked932 : (letI := codeOrder code932; indexedPredecessors code932.graph) = adj932 := by
  rw [← predecessorsFrom_eq, verticesChecked932, beq_iff_eq.mp edgesChecked932]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw932)

private theorem serial932 : serialCode code932 = [18, 288, 307, 561, 562] := Eq.refl [18, 288, 307, 561, 562]

private theorem decoded932 : decodeKey 4 [18, 288, 307, 561, 562] = some code932 := by
  rw [← serial932]
  exact decodeKey_serial code932 (by decide) (by decide +kernel)

private def code933 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 0, 2].get⟩

private def adj933 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 10], [4, 9, 11], [2, 7], [6, 8], [7, 9], [5, 8], [4, 11], [5, 10]]

private def witness933 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled933 : Vector Nat 12 := #v[0, 20, 60, 36, 43, 28, 20, 12, 8, 12, 6, 3]

private theorem bfs933 : bfsCheck 12 (adjData adj933) (witnessData witness933) = true := Eq.refl true

private theorem scores933 : scoresCheck 12 2 (witnessData witness933) scaled933.toList = true := Eq.refl true

private theorem margin933 : marginCheck 12 (adjData adj933) scaled933.toList = true := Eq.refl true

private def vertices933 : Vector code933.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code933.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code933.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code933.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code933.extra 4))⟩]

private def edges933 : List (code933.Vertex × code933.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code933.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code933.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code933.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code933.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code933.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code933.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code933.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code933.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code933.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code933.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code933.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code933.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code933.extra 4))⟩, Sum.inl 3)]

private theorem increasing933 : MostafaCompact.increasing (vertices933.toList.map (vertexKey code933)) = true := Eq.refl true

private theorem verticesChecked933 : (letI := codeOrder code933; vertexVector code933.Vertex) = vertices933 :=
  vertexVector_of_increasing code933 vertices933 increasing933

private theorem edgesChecked933 : ((orderedEdges code933) == edges933) = true := Eq.refl true

private theorem adjRaw933 : ((predecessorsFrom code933 vertices933 edges933).toList == adj933.toList) = true := Eq.refl true

private theorem adjChecked933 : (letI := codeOrder code933; indexedPredecessors code933.graph) = adj933 := by
  rw [← predecessorsFrom_eq, verticesChecked933, beq_iff_eq.mp edgesChecked933]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw933)

private theorem serial933 : serialCode code933 = [18, 288, 308, 560, 562] := Eq.refl [18, 288, 308, 560, 562]

private theorem decoded933 : decodeKey 4 [18, 288, 308, 560, 562] = some code933 := by
  rw [← serial933]
  exact decodeKey_serial code933 (by decide) (by decide +kernel)

private def code934 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 1, 1].get⟩

private def adj934 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 10, 11], [9, 10, 11], [2, 7], [6, 8], [7, 9], [5, 8], [4, 5], [4, 5]]

private def witness934 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 3), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 3), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 1), (4, 3), (3, 2), (1, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (0, 1), (4, 3), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 3), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 3), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(7, 3), (6, 3), (4, 3), (5, 3), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled934 : Vector Nat 12 := #v[0, 60, 180, 108, 113, 59, 70, 48, 34, 36, 30, 30]

private theorem bfs934 : bfsCheck 12 (adjData adj934) (witnessData witness934) = true := Eq.refl true

private theorem scores934 : scoresCheck 12 6 (witnessData witness934) scaled934.toList = true := Eq.refl true

private theorem margin934 : marginCheck 12 (adjData adj934) scaled934.toList = true := Eq.refl true

private def vertices934 : Vector code934.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code934.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code934.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code934.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code934.extra 4))⟩]

private def edges934 : List (code934.Vertex × code934.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code934.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code934.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code934.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code934.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code934.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code934.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code934.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code934.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code934.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code934.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code934.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code934.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code934.extra 4))⟩, Sum.inl 3)]

private theorem increasing934 : MostafaCompact.increasing (vertices934.toList.map (vertexKey code934)) = true := Eq.refl true

private theorem verticesChecked934 : (letI := codeOrder code934; vertexVector code934.Vertex) = vertices934 :=
  vertexVector_of_increasing code934 vertices934 increasing934

private theorem edgesChecked934 : ((orderedEdges code934) == edges934) = true := Eq.refl true

private theorem adjRaw934 : ((predecessorsFrom code934 vertices934 edges934).toList == adj934.toList) = true := Eq.refl true

private theorem adjChecked934 : (letI := codeOrder code934; indexedPredecessors code934.graph) = adj934 := by
  rw [← predecessorsFrom_eq, verticesChecked934, beq_iff_eq.mp edgesChecked934]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw934)

private theorem serial934 : serialCode code934 = [18, 288, 308, 561, 561] := Eq.refl [18, 288, 308, 561, 561]

private theorem decoded934 : decodeKey 4 [18, 288, 308, 561, 561] = some code934 := by
  rw [← serial934]
  exact decodeKey_serial code934 (by decide) (by decide +kernel)

private def code935 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 5, 0, 1].get⟩

private def adj935 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 11], [4, 10, 11], [2, 7], [6, 8], [7, 9], [8, 10], [5, 9], [4, 5]]

private def witness935 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled935 : Vector Nat 12 := #v[0, 20, 61, 36, 36, 24, 26, 18, 12, 11, 16, 0]

private theorem bfs935 : bfsCheck 12 (adjData adj935) (witnessData witness935) = true := Eq.refl true

private theorem scores935 : scoresCheck 12 2 (witnessData witness935) scaled935.toList = true := Eq.refl true

private theorem margin935 : marginCheck 12 (adjData adj935) scaled935.toList = true := Eq.refl true

private def vertices935 : Vector code935.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code935.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code935.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code935.extra 4))⟩]

private def edges935 : List (code935.Vertex × code935.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code935.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code935.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code935.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code935.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code935.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code935.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code935.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code935.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code935.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code935.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code935.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code935.extra 4))⟩, Sum.inl 3)]

private theorem increasing935 : MostafaCompact.increasing (vertices935.toList.map (vertexKey code935)) = true := Eq.refl true

private theorem verticesChecked935 : (letI := codeOrder code935; vertexVector code935.Vertex) = vertices935 :=
  vertexVector_of_increasing code935 vertices935 increasing935

private theorem edgesChecked935 : ((orderedEdges code935) == edges935) = true := Eq.refl true

private theorem adjRaw935 : ((predecessorsFrom code935 vertices935 edges935).toList == adj935.toList) = true := Eq.refl true

private theorem adjChecked935 : (letI := codeOrder code935; indexedPredecessors code935.graph) = adj935 := by
  rw [← predecessorsFrom_eq, verticesChecked935, beq_iff_eq.mp edgesChecked935]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw935)

private theorem serial935 : serialCode code935 = [18, 288, 309, 560, 561] := Eq.refl [18, 288, 309, 560, 561]

private theorem decoded935 : decodeKey 4 [18, 288, 309, 560, 561] = some code935 := by
  rw [← serial935]
  exact decodeKey_serial code935 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 924).take 12 = [[18, 288, 304, 563, 563], [18, 288, 305, 560, 565], [18, 288, 305, 561, 564], [18, 288, 305, 562, 563], [18, 288, 306, 560, 564], [18, 288, 306, 561, 563], [18, 288, 306, 562, 562], [18, 288, 307, 560, 563], [18, 288, 307, 561, 562], [18, 288, 308, 560, 562], [18, 288, 308, 561, 561], [18, 288, 309, 560, 561]] :=
  Eq.refl [[18, 288, 304, 563, 563], [18, 288, 305, 560, 565], [18, 288, 305, 561, 564], [18, 288, 305, 562, 563], [18, 288, 306, 560, 564], [18, 288, 306, 561, 563], [18, 288, 306, 562, 562], [18, 288, 307, 560, 563], [18, 288, 307, 561, 562], [18, 288, 308, 560, 562], [18, 288, 308, 561, 561], [18, 288, 309, 560, 561]]

theorem slice924 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 924 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded924 (MostafaFinal.strict_of_compact code924 adj924 witness924
    scaled924 6 adjChecked924.symm bfs924 scores924 margin924)
  (scoresOn_cons decoded925 (MostafaFinal.strict_of_compact code925 adj925 witness925
    scaled925 2 adjChecked925.symm bfs925 scores925 margin925)
  (scoresOn_cons decoded926 (MostafaFinal.strict_of_compact code926 adj926 witness926
    scaled926 2 adjChecked926.symm bfs926 scores926 margin926)
  (scoresOn_cons decoded927 (MostafaFinal.strict_of_compact code927 adj927 witness927
    scaled927 2 adjChecked927.symm bfs927 scores927 margin927)
  (scoresOn_cons decoded928 (MostafaFinal.strict_of_compact code928 adj928 witness928
    scaled928 2 adjChecked928.symm bfs928 scores928 margin928)
  (scoresOn_cons decoded929 (MostafaFinal.strict_of_compact code929 adj929 witness929
    scaled929 6 adjChecked929.symm bfs929 scores929 margin929)
  (scoresOn_cons decoded930 (MostafaFinal.strict_of_compact code930 adj930 witness930
    scaled930 2 adjChecked930.symm bfs930 scores930 margin930)
  (scoresOn_cons decoded931 (MostafaFinal.strict_of_compact code931 adj931 witness931
    scaled931 2 adjChecked931.symm bfs931 scores931 margin931)
  (scoresOn_cons decoded932 (MostafaFinal.strict_of_compact code932 adj932 witness932
    scaled932 2 adjChecked932.symm bfs932 scores932 margin932)
  (scoresOn_cons decoded933 (MostafaFinal.strict_of_compact code933 adj933 witness933
    scaled933 2 adjChecked933.symm bfs933 scores933 margin933)
  (scoresOn_cons decoded934 (MostafaFinal.strict_of_compact code934 adj934 witness934
    scaled934 6 adjChecked934.symm bfs934 scores934 margin934)
  (scoresOn_cons decoded935 (MostafaFinal.strict_of_compact code935 adj935 witness935
    scaled935 2 adjChecked935.symm bfs935 scores935 margin935)
  (scoresOn_nil 4)))))))))))))

end Orbit4At924N12Extra
