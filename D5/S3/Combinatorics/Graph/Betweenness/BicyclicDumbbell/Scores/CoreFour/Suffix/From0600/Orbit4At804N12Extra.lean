/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At804N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 804 through 815. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At804N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code804 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 2, 1, 2].get⟩

private def adj804 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 8, 9], [7, 8, 10], [2, 7], [5, 6], [4, 5], [4, 10], [5, 9]]

private def witness804 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled804 : Vector Nat 11 := #v[0, 18, 48, 32, 33, 12, 13, 9, 7, 10, 4]

private theorem bfs804 : bfsCheck 11 (adjData adj804) (witnessData witness804) = true := Eq.refl true

private theorem scores804 : scoresCheck 11 2 (witnessData witness804) scaled804.toList = true := Eq.refl true

private theorem margin804 : marginCheck 11 (adjData adj804) scaled804.toList = true := Eq.refl true

private def vertices804 : Vector code804.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code804.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code804.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code804.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code804.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code804.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code804.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code804.extra 4))⟩]

private def edges804 : List (code804.Vertex × code804.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code804.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code804.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code804.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code804.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code804.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code804.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code804.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code804.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code804.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code804.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code804.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code804.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code804.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code804.extra 4))⟩, Sum.inl 3)]

private theorem increasing804 : MostafaCompact.increasing (vertices804.toList.map (vertexKey code804)) = true := Eq.refl true

private theorem verticesChecked804 : (letI := codeOrder code804; vertexVector code804.Vertex) = vertices804 :=
  vertexVector_of_increasing code804 vertices804 increasing804

private theorem edgesChecked804 : ((orderedEdges code804) == edges804) = true := Eq.refl true

private theorem adjRaw804 : ((predecessorsFrom code804 vertices804 edges804).toList == adj804.toList) = true := Eq.refl true

private theorem adjChecked804 : (letI := codeOrder code804; indexedPredecessors code804.graph) = adj804 := by
  rw [← predecessorsFrom_eq, verticesChecked804, beq_iff_eq.mp edgesChecked804]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw804)

private theorem serial804 : serialCode code804 = [18, 288, 306, 561, 562] := Eq.refl [18, 288, 306, 561, 562]

private theorem decoded804 : decodeKey 4 [18, 288, 306, 561, 562] = some code804 := by
  rw [← serial804]
  exact decodeKey_serial code804 (by decide) (by decide +kernel)

private def code805 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 0, 2].get⟩

private def adj805 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 9], [4, 8, 10], [2, 7], [6, 8], [5, 7], [4, 10], [5, 9]]

private def witness805 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 2), (3, 1), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (1, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled805 : Vector Nat 11 := #v[0, 54, 150, 96, 107, 62, 41, 23, 24, 17, 8]

private theorem bfs805 : bfsCheck 11 (adjData adj805) (witnessData witness805) = true := Eq.refl true

private theorem scores805 : scoresCheck 11 6 (witnessData witness805) scaled805.toList = true := Eq.refl true

private theorem margin805 : marginCheck 11 (adjData adj805) scaled805.toList = true := Eq.refl true

private def vertices805 : Vector code805.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code805.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code805.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code805.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code805.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code805.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code805.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code805.extra 4))⟩]

private def edges805 : List (code805.Vertex × code805.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code805.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code805.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code805.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code805.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code805.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code805.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code805.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code805.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code805.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code805.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code805.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code805.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code805.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code805.extra 4))⟩, Sum.inl 3)]

private theorem increasing805 : MostafaCompact.increasing (vertices805.toList.map (vertexKey code805)) = true := Eq.refl true

private theorem verticesChecked805 : (letI := codeOrder code805; vertexVector code805.Vertex) = vertices805 :=
  vertexVector_of_increasing code805 vertices805 increasing805

private theorem edgesChecked805 : ((orderedEdges code805) == edges805) = true := Eq.refl true

private theorem adjRaw805 : ((predecessorsFrom code805 vertices805 edges805).toList == adj805.toList) = true := Eq.refl true

private theorem adjChecked805 : (letI := codeOrder code805; indexedPredecessors code805.graph) = adj805 := by
  rw [← predecessorsFrom_eq, verticesChecked805, beq_iff_eq.mp edgesChecked805]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw805)

private theorem serial805 : serialCode code805 = [18, 288, 307, 560, 562] := Eq.refl [18, 288, 307, 560, 562]

private theorem decoded805 : decodeKey 4 [18, 288, 307, 560, 562] = some code805 := by
  rw [← serial805]
  exact decodeKey_serial code805 (by decide) (by decide +kernel)

private def code806 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 3, 1, 1].get⟩

private def adj806 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 9, 10], [8, 9, 10], [2, 7], [6, 8], [5, 7], [4, 5], [4, 5]]

private def witness806 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (2, 1), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled806 : Vector Nat 11 := #v[0, 18, 50, 32, 29, 11, 18, 12, 8, 6, 6]

private theorem bfs806 : bfsCheck 11 (adjData adj806) (witnessData witness806) = true := Eq.refl true

private theorem scores806 : scoresCheck 11 2 (witnessData witness806) scaled806.toList = true := Eq.refl true

private theorem margin806 : marginCheck 11 (adjData adj806) scaled806.toList = true := Eq.refl true

private def vertices806 : Vector code806.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code806.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code806.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code806.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code806.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code806.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code806.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code806.extra 4))⟩]

private def edges806 : List (code806.Vertex × code806.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code806.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code806.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code806.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code806.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code806.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code806.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code806.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code806.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code806.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code806.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code806.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code806.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code806.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code806.extra 4))⟩, Sum.inl 3)]

private theorem increasing806 : MostafaCompact.increasing (vertices806.toList.map (vertexKey code806)) = true := Eq.refl true

private theorem verticesChecked806 : (letI := codeOrder code806; vertexVector code806.Vertex) = vertices806 :=
  vertexVector_of_increasing code806 vertices806 increasing806

private theorem edgesChecked806 : ((orderedEdges code806) == edges806) = true := Eq.refl true

private theorem adjRaw806 : ((predecessorsFrom code806 vertices806 edges806).toList == adj806.toList) = true := Eq.refl true

private theorem adjChecked806 : (letI := codeOrder code806; indexedPredecessors code806.graph) = adj806 := by
  rw [← predecessorsFrom_eq, verticesChecked806, beq_iff_eq.mp edgesChecked806]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw806)

private theorem serial806 : serialCode code806 = [18, 288, 307, 561, 561] := Eq.refl [18, 288, 307, 561, 561]

private theorem decoded806 : decodeKey 4 [18, 288, 307, 561, 561] = some code806 := by
  rw [← serial806]
  exact decodeKey_serial code806 (by decide) (by decide +kernel)

private def code807 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 4, 0, 1].get⟩

private def adj807 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 10], [4, 9, 10], [2, 7], [6, 8], [7, 9], [5, 8], [4, 5]]

private def witness807 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled807 : Vector Nat 11 := #v[0, 18, 51, 32, 29, 17, 19, 12, 7, 9, 0]

private theorem bfs807 : bfsCheck 11 (adjData adj807) (witnessData witness807) = true := Eq.refl true

private theorem scores807 : scoresCheck 11 2 (witnessData witness807) scaled807.toList = true := Eq.refl true

private theorem margin807 : marginCheck 11 (adjData adj807) scaled807.toList = true := Eq.refl true

private def vertices807 : Vector code807.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code807.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code807.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code807.extra 4))⟩]

private def edges807 : List (code807.Vertex × code807.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code807.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code807.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code807.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code807.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code807.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code807.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code807.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code807.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code807.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code807.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code807.extra 4))⟩, Sum.inl 3)]

private theorem increasing807 : MostafaCompact.increasing (vertices807.toList.map (vertexKey code807)) = true := Eq.refl true

private theorem verticesChecked807 : (letI := codeOrder code807; vertexVector code807.Vertex) = vertices807 :=
  vertexVector_of_increasing code807 vertices807 increasing807

private theorem edgesChecked807 : ((orderedEdges code807) == edges807) = true := Eq.refl true

private theorem adjRaw807 : ((predecessorsFrom code807 vertices807 edges807).toList == adj807.toList) = true := Eq.refl true

private theorem adjChecked807 : (letI := codeOrder code807; indexedPredecessors code807.graph) = adj807 := by
  rw [← predecessorsFrom_eq, verticesChecked807, beq_iff_eq.mp edgesChecked807]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw807)

private theorem serial807 : serialCode code807 = [18, 288, 308, 560, 561] := Eq.refl [18, 288, 308, 560, 561]

private theorem decoded807 : decodeKey 4 [18, 288, 308, 560, 561] = some code807 := by
  rw [← serial807]
  exact decodeKey_serial code807 (by decide) (by decide +kernel)

private def code808 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 0, 3].get⟩

private def adj808 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 8], [2, 4], [4, 7, 10], [2, 6], [4, 9], [8, 10], [6, 9]]

private def witness808 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled808 : Vector Nat 11 := #v[0, 18, 44, 32, 24, 20, 24, 20, 8, 2, 8]

private theorem bfs808 : bfsCheck 11 (adjData adj808) (witnessData witness808) = true := Eq.refl true

private theorem scores808 : scoresCheck 11 2 (witnessData witness808) scaled808.toList = true := Eq.refl true

private theorem margin808 : marginCheck 11 (adjData adj808) scaled808.toList = true := Eq.refl true

private def vertices808 : Vector code808.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code808.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code808.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code808.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code808.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code808.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code808.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code808.extra 4))⟩]

private def edges808 : List (code808.Vertex × code808.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code808.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code808.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code808.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code808.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code808.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code808.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code808.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code808.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code808.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code808.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code808.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code808.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code808.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code808.extra 4))⟩, Sum.inl 3)]

private theorem increasing808 : MostafaCompact.increasing (vertices808.toList.map (vertexKey code808)) = true := Eq.refl true

private theorem verticesChecked808 : (letI := codeOrder code808; vertexVector code808.Vertex) = vertices808 :=
  vertexVector_of_increasing code808 vertices808 increasing808

private theorem edgesChecked808 : ((orderedEdges code808) == edges808) = true := Eq.refl true

private theorem adjRaw808 : ((predecessorsFrom code808 vertices808 edges808).toList == adj808.toList) = true := Eq.refl true

private theorem adjChecked808 : (letI := codeOrder code808; indexedPredecessors code808.graph) = adj808 := by
  rw [← predecessorsFrom_eq, verticesChecked808, beq_iff_eq.mp edgesChecked808]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw808)

private theorem serial808 : serialCode code808 = [18, 289, 305, 560, 563] := Eq.refl [18, 289, 305, 560, 563]

private theorem decoded808 : decodeKey 4 [18, 289, 305, 560, 563] = some code808 := by
  rw [← serial808]
  exact decodeKey_serial code808 (by decide) (by decide +kernel)

private def code809 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 1, 1, 2].get⟩

private def adj809 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 8, 9], [2, 4], [7, 8, 10], [2, 6], [4, 6], [4, 10], [6, 9]]

private def witness809 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (5, 1), (4, 1), (6, 2), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (4, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 2), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (2, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled809 : Vector Nat 11 := #v[0, 18, 46, 32, 21, 21, 21, 21, 4, 4, 4]

private theorem bfs809 : bfsCheck 11 (adjData adj809) (witnessData witness809) = true := Eq.refl true

private theorem scores809 : scoresCheck 11 2 (witnessData witness809) scaled809.toList = true := Eq.refl true

private theorem margin809 : marginCheck 11 (adjData adj809) scaled809.toList = true := Eq.refl true

private def vertices809 : Vector code809.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code809.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code809.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code809.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code809.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code809.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code809.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code809.extra 4))⟩]

private def edges809 : List (code809.Vertex × code809.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code809.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code809.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code809.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code809.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code809.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code809.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code809.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code809.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code809.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code809.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code809.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code809.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code809.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code809.extra 4))⟩, Sum.inl 3)]

private theorem increasing809 : MostafaCompact.increasing (vertices809.toList.map (vertexKey code809)) = true := Eq.refl true

private theorem verticesChecked809 : (letI := codeOrder code809; vertexVector code809.Vertex) = vertices809 :=
  vertexVector_of_increasing code809 vertices809 increasing809

private theorem edgesChecked809 : ((orderedEdges code809) == edges809) = true := Eq.refl true

private theorem adjRaw809 : ((predecessorsFrom code809 vertices809 edges809).toList == adj809.toList) = true := Eq.refl true

private theorem adjChecked809 : (letI := codeOrder code809; indexedPredecessors code809.graph) = adj809 := by
  rw [← predecessorsFrom_eq, verticesChecked809, beq_iff_eq.mp edgesChecked809]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw809)

private theorem serial809 : serialCode code809 = [18, 289, 305, 561, 562] := Eq.refl [18, 289, 305, 561, 562]

private theorem decoded809 : decodeKey 4 [18, 289, 305, 561, 562] = some code809 := by
  rw [← serial809]
  exact decodeKey_serial code809 (by decide) (by decide +kernel)

private def code810 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 0, 2].get⟩

private def adj810 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 9], [2, 4], [4, 8, 10], [2, 8], [6, 7], [4, 10], [6, 9]]

private def witness810 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 2), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 2), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 2), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 2), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 2), (2, 1), (1, 1), (2, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (3, 2)], #v[(6, 2), (5, 2), (3, 2), (4, 2), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (0, 1), (1, 1), (4, 3), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (2, 2), (4, 3), (3, 2), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (4, 3), (5, 3), (2, 2), (3, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled810 : Vector Nat 11 := #v[0, 54, 140, 96, 83, 81, 56, 47, 39, 14, 8]

private theorem bfs810 : bfsCheck 11 (adjData adj810) (witnessData witness810) = true := Eq.refl true

private theorem scores810 : scoresCheck 11 6 (witnessData witness810) scaled810.toList = true := Eq.refl true

private theorem margin810 : marginCheck 11 (adjData adj810) scaled810.toList = true := Eq.refl true

private def vertices810 : Vector code810.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code810.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code810.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code810.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code810.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code810.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code810.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code810.extra 4))⟩]

private def edges810 : List (code810.Vertex × code810.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code810.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code810.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code810.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code810.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code810.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code810.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code810.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code810.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code810.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code810.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code810.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code810.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code810.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code810.extra 4))⟩, Sum.inl 3)]

private theorem increasing810 : MostafaCompact.increasing (vertices810.toList.map (vertexKey code810)) = true := Eq.refl true

private theorem verticesChecked810 : (letI := codeOrder code810; vertexVector code810.Vertex) = vertices810 :=
  vertexVector_of_increasing code810 vertices810 increasing810

private theorem edgesChecked810 : ((orderedEdges code810) == edges810) = true := Eq.refl true

private theorem adjRaw810 : ((predecessorsFrom code810 vertices810 edges810).toList == adj810.toList) = true := Eq.refl true

private theorem adjChecked810 : (letI := codeOrder code810; indexedPredecessors code810.graph) = adj810 := by
  rw [← predecessorsFrom_eq, verticesChecked810, beq_iff_eq.mp edgesChecked810]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw810)

private theorem serial810 : serialCode code810 = [18, 289, 306, 560, 562] := Eq.refl [18, 289, 306, 560, 562]

private theorem decoded810 : decodeKey 4 [18, 289, 306, 560, 562] = some code810 := by
  rw [← serial810]
  exact decodeKey_serial code810 (by decide) (by decide +kernel)

private def code811 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 2, 1, 1].get⟩

private def adj811 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 9, 10], [2, 4], [8, 9, 10], [2, 8], [6, 7], [4, 6], [4, 6]]

private def witness811 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 2), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 2), (3, 2), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (3, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled811 : Vector Nat 11 := #v[0, 18, 48, 32, 23, 26, 11, 18, 14, 3, 3]

private theorem bfs811 : bfsCheck 11 (adjData adj811) (witnessData witness811) = true := Eq.refl true

private theorem scores811 : scoresCheck 11 2 (witnessData witness811) scaled811.toList = true := Eq.refl true

private theorem margin811 : marginCheck 11 (adjData adj811) scaled811.toList = true := Eq.refl true

private def vertices811 : Vector code811.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code811.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code811.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code811.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code811.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code811.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code811.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code811.extra 4))⟩]

private def edges811 : List (code811.Vertex × code811.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code811.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code811.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code811.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code811.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code811.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code811.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code811.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code811.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code811.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code811.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code811.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code811.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code811.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code811.extra 4))⟩, Sum.inl 3)]

private theorem increasing811 : MostafaCompact.increasing (vertices811.toList.map (vertexKey code811)) = true := Eq.refl true

private theorem verticesChecked811 : (letI := codeOrder code811; vertexVector code811.Vertex) = vertices811 :=
  vertexVector_of_increasing code811 vertices811 increasing811

private theorem edgesChecked811 : ((orderedEdges code811) == edges811) = true := Eq.refl true

private theorem adjRaw811 : ((predecessorsFrom code811 vertices811 edges811).toList == adj811.toList) = true := Eq.refl true

private theorem adjChecked811 : (letI := codeOrder code811; indexedPredecessors code811.graph) = adj811 := by
  rw [← predecessorsFrom_eq, verticesChecked811, beq_iff_eq.mp edgesChecked811]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw811)

private theorem serial811 : serialCode code811 = [18, 289, 306, 561, 561] := Eq.refl [18, 289, 306, 561, 561]

private theorem decoded811 : decodeKey 4 [18, 289, 306, 561, 561] = some code811 := by
  rw [← serial811]
  exact decodeKey_serial code811 (by decide) (by decide +kernel)

private def code812 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 1, 3, 0, 1].get⟩

private def adj812 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 7], [1, 2], [5, 6, 10], [2, 4], [4, 9, 10], [2, 8], [7, 9], [6, 8], [4, 6]]

private def witness812 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (4, 1), (6, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 2)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (0, 1)]]

private def scaled812 : Vector Nat 11 := #v[0, 18, 49, 32, 23, 27, 11, 18, 13, 9, 0]

private theorem bfs812 : bfsCheck 11 (adjData adj812) (witnessData witness812) = true := Eq.refl true

private theorem scores812 : scoresCheck 11 2 (witnessData witness812) scaled812.toList = true := Eq.refl true

private theorem margin812 : marginCheck 11 (adjData adj812) scaled812.toList = true := Eq.refl true

private def vertices812 : Vector code812.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code812.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code812.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code812.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code812.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code812.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code812.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code812.extra 4))⟩]

private def edges812 : List (code812.Vertex × code812.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code812.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code812.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code812.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code812.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code812.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code812.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code812.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code812.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code812.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code812.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code812.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code812.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code812.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code812.extra 4))⟩, Sum.inl 3)]

private theorem increasing812 : MostafaCompact.increasing (vertices812.toList.map (vertexKey code812)) = true := Eq.refl true

private theorem verticesChecked812 : (letI := codeOrder code812; vertexVector code812.Vertex) = vertices812 :=
  vertexVector_of_increasing code812 vertices812 increasing812

private theorem edgesChecked812 : ((orderedEdges code812) == edges812) = true := Eq.refl true

private theorem adjRaw812 : ((predecessorsFrom code812 vertices812 edges812).toList == adj812.toList) = true := Eq.refl true

private theorem adjChecked812 : (letI := codeOrder code812; indexedPredecessors code812.graph) = adj812 := by
  rw [← predecessorsFrom_eq, verticesChecked812, beq_iff_eq.mp edgesChecked812]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw812)

private theorem serial812 : serialCode code812 = [18, 289, 307, 560, 561] := Eq.refl [18, 289, 307, 560, 561]

private theorem decoded812 : decodeKey 4 [18, 289, 307, 560, 561] = some code812 := by
  rw [← serial812]
  exact decodeKey_serial code812 (by decide) (by decide +kernel)

private def code813 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 2, 2, 0, 1].get⟩

private def adj813 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [3, 5, 8], [1, 2], [6, 7, 10], [2, 7], [4, 9, 10], [4, 5], [2, 9], [6, 8], [4, 6]]

private def witness813 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (4, 1), (6, 1), (5, 1), (4, 1), (5, 1), (7, 2)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled813 : Vector Nat 11 := #v[0, 18, 48, 32, 14, 22, 14, 18, 22, 18, 0]

private theorem bfs813 : bfsCheck 11 (adjData adj813) (witnessData witness813) = true := Eq.refl true

private theorem scores813 : scoresCheck 11 2 (witnessData witness813) scaled813.toList = true := Eq.refl true

private theorem margin813 : marginCheck 11 (adjData adj813) scaled813.toList = true := Eq.refl true

private def vertices813 : Vector code813.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code813.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code813.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code813.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code813.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code813.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code813.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code813.extra 4))⟩]

private def edges813 : List (code813.Vertex × code813.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code813.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code813.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code813.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code813.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code813.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code813.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code813.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code813.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code813.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code813.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code813.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code813.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code813.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code813.extra 4))⟩, Sum.inl 3)]

private theorem increasing813 : MostafaCompact.increasing (vertices813.toList.map (vertexKey code813)) = true := Eq.refl true

private theorem verticesChecked813 : (letI := codeOrder code813; vertexVector code813.Vertex) = vertices813 :=
  vertexVector_of_increasing code813 vertices813 increasing813

private theorem edgesChecked813 : ((orderedEdges code813) == edges813) = true := Eq.refl true

private theorem adjRaw813 : ((predecessorsFrom code813 vertices813 edges813).toList == adj813.toList) = true := Eq.refl true

private theorem adjChecked813 : (letI := codeOrder code813; indexedPredecessors code813.graph) = adj813 := by
  rw [← predecessorsFrom_eq, verticesChecked813, beq_iff_eq.mp edgesChecked813]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw813)

private theorem serial813 : serialCode code813 = [18, 290, 306, 560, 561] := Eq.refl [18, 290, 306, 560, 561]

private theorem decoded813 : decodeKey 4 [18, 290, 306, 560, 561] = some code813 := by
  rw [← serial813]
  exact decodeKey_serial code813 (by decide) (by decide +kernel)

private def code814 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 0, 4].get⟩

private def adj814 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 5, 7], [2, 4, 10], [2, 3], [4, 8], [7, 9], [8, 10], [5, 9]]

private def witness814 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (3, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled814 : Vector Nat 11 := #v[0, 18, 48, 32, 24, 24, 42, 14, 4, 4, 14]

private theorem bfs814 : bfsCheck 11 (adjData adj814) (witnessData witness814) = true := Eq.refl true

private theorem scores814 : scoresCheck 11 2 (witnessData witness814) scaled814.toList = true := Eq.refl true

private theorem margin814 : marginCheck 11 (adjData adj814) scaled814.toList = true := Eq.refl true

private def vertices814 : Vector code814.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code814.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code814.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code814.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code814.extra 4))⟩]

private def edges814 : List (code814.Vertex × code814.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code814.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code814.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code814.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code814.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code814.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code814.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code814.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code814.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code814.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code814.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code814.extra 4))⟩, Sum.inl 3)]

private theorem increasing814 : MostafaCompact.increasing (vertices814.toList.map (vertexKey code814)) = true := Eq.refl true

private theorem verticesChecked814 : (letI := codeOrder code814; vertexVector code814.Vertex) = vertices814 :=
  vertexVector_of_increasing code814 vertices814 increasing814

private theorem edgesChecked814 : ((orderedEdges code814) == edges814) = true := Eq.refl true

private theorem adjRaw814 : ((predecessorsFrom code814 vertices814 edges814).toList == adj814.toList) = true := Eq.refl true

private theorem adjChecked814 : (letI := codeOrder code814; indexedPredecessors code814.graph) = adj814 := by
  rw [← predecessorsFrom_eq, verticesChecked814, beq_iff_eq.mp edgesChecked814]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw814)

private theorem serial814 : serialCode code814 = [19, 288, 304, 560, 564] := Eq.refl [19, 288, 304, 560, 564]

private theorem decoded814 : decodeKey 4 [19, 288, 304, 560, 564] = some code814 := by
  rw [← serial814]
  exact decodeKey_serial code814 (by decide) (by decide +kernel)

private def code815 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 1, 3].get⟩

private def adj815 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 8], [2, 7, 10], [2, 3], [4, 5], [4, 9], [8, 10], [5, 9]]

private def witness815 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 2), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 2), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (0, 1), (2, 1), (1, 1), (3, 3), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 2), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (1, 1), (3, 2), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 3), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (2, 1), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 3), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled815 : Vector Nat 11 := #v[0, 54, 151, 96, 73, 73, 126, 7, 26, 10, 26]

private theorem bfs815 : bfsCheck 11 (adjData adj815) (witnessData witness815) = true := Eq.refl true

private theorem scores815 : scoresCheck 11 6 (witnessData witness815) scaled815.toList = true := Eq.refl true

private theorem margin815 : marginCheck 11 (adjData adj815) scaled815.toList = true := Eq.refl true

private def vertices815 : Vector code815.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code815.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code815.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code815.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code815.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code815.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code815.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code815.extra 4))⟩]

private def edges815 : List (code815.Vertex × code815.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code815.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code815.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code815.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code815.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code815.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code815.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code815.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code815.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code815.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code815.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code815.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code815.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code815.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code815.extra 4))⟩, Sum.inl 3)]

private theorem increasing815 : MostafaCompact.increasing (vertices815.toList.map (vertexKey code815)) = true := Eq.refl true

private theorem verticesChecked815 : (letI := codeOrder code815; vertexVector code815.Vertex) = vertices815 :=
  vertexVector_of_increasing code815 vertices815 increasing815

private theorem edgesChecked815 : ((orderedEdges code815) == edges815) = true := Eq.refl true

private theorem adjRaw815 : ((predecessorsFrom code815 vertices815 edges815).toList == adj815.toList) = true := Eq.refl true

private theorem adjChecked815 : (letI := codeOrder code815; indexedPredecessors code815.graph) = adj815 := by
  rw [← predecessorsFrom_eq, verticesChecked815, beq_iff_eq.mp edgesChecked815]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw815)

private theorem serial815 : serialCode code815 = [19, 288, 304, 561, 563] := Eq.refl [19, 288, 304, 561, 563]

private theorem decoded815 : decodeKey 4 [19, 288, 304, 561, 563] = some code815 := by
  rw [← serial815]
  exact decodeKey_serial code815 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 804).take 12 = [[18, 288, 306, 561, 562], [18, 288, 307, 560, 562], [18, 288, 307, 561, 561], [18, 288, 308, 560, 561], [18, 289, 305, 560, 563], [18, 289, 305, 561, 562], [18, 289, 306, 560, 562], [18, 289, 306, 561, 561], [18, 289, 307, 560, 561], [18, 290, 306, 560, 561], [19, 288, 304, 560, 564], [19, 288, 304, 561, 563]] :=
  Eq.refl [[18, 288, 306, 561, 562], [18, 288, 307, 560, 562], [18, 288, 307, 561, 561], [18, 288, 308, 560, 561], [18, 289, 305, 560, 563], [18, 289, 305, 561, 562], [18, 289, 306, 560, 562], [18, 289, 306, 561, 561], [18, 289, 307, 560, 561], [18, 290, 306, 560, 561], [19, 288, 304, 560, 564], [19, 288, 304, 561, 563]]

theorem slice804 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 804 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded804 (MostafaFinal.strict_of_compact code804 adj804 witness804
    scaled804 2 adjChecked804.symm bfs804 scores804 margin804)
  (scoresOn_cons decoded805 (MostafaFinal.strict_of_compact code805 adj805 witness805
    scaled805 6 adjChecked805.symm bfs805 scores805 margin805)
  (scoresOn_cons decoded806 (MostafaFinal.strict_of_compact code806 adj806 witness806
    scaled806 2 adjChecked806.symm bfs806 scores806 margin806)
  (scoresOn_cons decoded807 (MostafaFinal.strict_of_compact code807 adj807 witness807
    scaled807 2 adjChecked807.symm bfs807 scores807 margin807)
  (scoresOn_cons decoded808 (MostafaFinal.strict_of_compact code808 adj808 witness808
    scaled808 2 adjChecked808.symm bfs808 scores808 margin808)
  (scoresOn_cons decoded809 (MostafaFinal.strict_of_compact code809 adj809 witness809
    scaled809 2 adjChecked809.symm bfs809 scores809 margin809)
  (scoresOn_cons decoded810 (MostafaFinal.strict_of_compact code810 adj810 witness810
    scaled810 6 adjChecked810.symm bfs810 scores810 margin810)
  (scoresOn_cons decoded811 (MostafaFinal.strict_of_compact code811 adj811 witness811
    scaled811 2 adjChecked811.symm bfs811 scores811 margin811)
  (scoresOn_cons decoded812 (MostafaFinal.strict_of_compact code812 adj812 witness812
    scaled812 2 adjChecked812.symm bfs812 scores812 margin812)
  (scoresOn_cons decoded813 (MostafaFinal.strict_of_compact code813 adj813 witness813
    scaled813 2 adjChecked813.symm bfs813 scores813 margin813)
  (scoresOn_cons decoded814 (MostafaFinal.strict_of_compact code814 adj814 witness814
    scaled814 2 adjChecked814.symm bfs814 scores814 margin814)
  (scoresOn_cons decoded815 (MostafaFinal.strict_of_compact code815 adj815 witness815
    scaled815 6 adjChecked815.symm bfs815 scores815 margin815)
  (scoresOn_nil 4)))))))))))))

end Orbit4At804N12Extra
