/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At912N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 912 through 923. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At912N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code912 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 0, 2].get⟩

private def adj912 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 10], [2, 3], [3, 9, 11], [2, 7], [6, 8], [7, 9], [5, 8], [3, 11], [5, 10]]

private def witness912 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (6, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (5, 3), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled912 : Vector Nat 12 := #v[0, 60, 147, 116, 105, 86, 59, 47, 45, 51, 17, 11]

private theorem bfs912 : bfsCheck 12 (adjData adj912) (witnessData witness912) = true := Eq.refl true

private theorem scores912 : scoresCheck 12 6 (witnessData witness912) scaled912.toList = true := Eq.refl true

private theorem margin912 : marginCheck 12 (adjData adj912) scaled912.toList = true := Eq.refl true

private def vertices912 : Vector code912.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code912.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code912.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code912.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code912.extra 4))⟩]

private def edges912 : List (code912.Vertex × code912.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code912.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code912.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code912.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code912.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code912.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code912.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code912.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code912.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code912.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code912.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code912.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code912.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code912.extra 4))⟩, Sum.inl 3)]

private theorem increasing912 : MostafaCompact.increasing (vertices912.toList.map (vertexKey code912)) = true := Eq.refl true

private theorem verticesChecked912 : (letI := codeOrder code912; vertexVector code912.Vertex) = vertices912 :=
  vertexVector_of_increasing code912 vertices912 increasing912

private theorem edgesChecked912 : ((orderedEdges code912) == edges912) = true := Eq.refl true

private theorem adjRaw912 : ((predecessorsFrom code912 vertices912 edges912).toList == adj912.toList) = true := Eq.refl true

private theorem adjChecked912 : (letI := codeOrder code912; indexedPredecessors code912.graph) = adj912 := by
  rw [← predecessorsFrom_eq, verticesChecked912, beq_iff_eq.mp edgesChecked912]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw912)

private theorem serial912 : serialCode code912 = [17, 289, 308, 560, 562] := Eq.refl [17, 289, 308, 560, 562]

private theorem decoded912 : decodeKey 4 [17, 289, 308, 560, 562] = some code912 := by
  rw [← serial912]
  exact decodeKey_serial code912 (by decide) (by decide +kernel)

private def code913 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 4, 1, 1].get⟩

private def adj913 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 10, 11], [2, 3], [9, 10, 11], [2, 7], [6, 8], [7, 9], [5, 8], [3, 5], [3, 5]]

private def witness913 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (6, 2), (3, 1), (4, 1), (5, 1), (6, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (5, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (2, 2), (3, 2), (0, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 2), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled913 : Vector Nat 12 := #v[0, 20, 50, 31, 32, 19, 24, 20, 18, 16, 8, 8]

private theorem bfs913 : bfsCheck 12 (adjData adj913) (witnessData witness913) = true := Eq.refl true

private theorem scores913 : scoresCheck 12 2 (witnessData witness913) scaled913.toList = true := Eq.refl true

private theorem margin913 : marginCheck 12 (adjData adj913) scaled913.toList = true := Eq.refl true

private def vertices913 : Vector code913.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code913.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code913.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code913.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code913.extra 4))⟩]

private def edges913 : List (code913.Vertex × code913.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code913.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code913.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code913.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code913.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code913.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code913.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code913.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code913.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code913.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code913.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code913.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code913.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code913.extra 4))⟩, Sum.inl 3)]

private theorem increasing913 : MostafaCompact.increasing (vertices913.toList.map (vertexKey code913)) = true := Eq.refl true

private theorem verticesChecked913 : (letI := codeOrder code913; vertexVector code913.Vertex) = vertices913 :=
  vertexVector_of_increasing code913 vertices913 increasing913

private theorem edgesChecked913 : ((orderedEdges code913) == edges913) = true := Eq.refl true

private theorem adjRaw913 : ((predecessorsFrom code913 vertices913 edges913).toList == adj913.toList) = true := Eq.refl true

private theorem adjChecked913 : (letI := codeOrder code913; indexedPredecessors code913.graph) = adj913 := by
  rw [← predecessorsFrom_eq, verticesChecked913, beq_iff_eq.mp edgesChecked913]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw913)

private theorem serial913 : serialCode code913 = [17, 289, 308, 561, 561] := Eq.refl [17, 289, 308, 561, 561]

private theorem decoded913 : decodeKey 4 [17, 289, 308, 561, 561] = some code913 := by
  rw [← serial913]
  exact decodeKey_serial code913 (by decide) (by decide +kernel)

private def code914 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 1, 5, 0, 1].get⟩

private def adj914 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 6], [4, 5, 11], [2, 3], [3, 10, 11], [2, 7], [6, 8], [7, 9], [8, 10], [5, 9], [3, 5]]

private def witness914 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled914 : Vector Nat 12 := #v[0, 20, 51, 31, 33, 23, 25, 20, 17, 15, 17, 0]

private theorem bfs914 : bfsCheck 12 (adjData adj914) (witnessData witness914) = true := Eq.refl true

private theorem scores914 : scoresCheck 12 2 (witnessData witness914) scaled914.toList = true := Eq.refl true

private theorem margin914 : marginCheck 12 (adjData adj914) scaled914.toList = true := Eq.refl true

private def vertices914 : Vector code914.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code914.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code914.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code914.extra 4))⟩]

private def edges914 : List (code914.Vertex × code914.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code914.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code914.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code914.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code914.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code914.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code914.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code914.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code914.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code914.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code914.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code914.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code914.extra 4))⟩, Sum.inl 3)]

private theorem increasing914 : MostafaCompact.increasing (vertices914.toList.map (vertexKey code914)) = true := Eq.refl true

private theorem verticesChecked914 : (letI := codeOrder code914; vertexVector code914.Vertex) = vertices914 :=
  vertexVector_of_increasing code914 vertices914 increasing914

private theorem edgesChecked914 : ((orderedEdges code914) == edges914) = true := Eq.refl true

private theorem adjRaw914 : ((predecessorsFrom code914 vertices914 edges914).toList == adj914.toList) = true := Eq.refl true

private theorem adjChecked914 : (letI := codeOrder code914; indexedPredecessors code914.graph) = adj914 := by
  rw [← predecessorsFrom_eq, verticesChecked914, beq_iff_eq.mp edgesChecked914]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw914)

private theorem serial914 : serialCode code914 = [17, 289, 309, 560, 561] := Eq.refl [17, 289, 309, 560, 561]

private theorem decoded914 : decodeKey 4 [17, 289, 309, 560, 561] = some code914 := by
  rw [← serial914]
  exact decodeKey_serial code914 (by decide) (by decide +kernel)

private def code915 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 0, 3].get⟩

private def adj915 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 9], [2, 6], [3, 8, 11], [3, 4], [2, 8], [5, 7], [3, 10], [9, 11], [5, 10]]

private def witness915 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled915 : Vector Nat 12 := #v[0, 20, 42, 33, 23, 33, 25, 23, 25, 9, 2, 9]

private theorem bfs915 : bfsCheck 12 (adjData adj915) (witnessData witness915) = true := Eq.refl true

private theorem scores915 : scoresCheck 12 2 (witnessData witness915) scaled915.toList = true := Eq.refl true

private theorem margin915 : marginCheck 12 (adjData adj915) scaled915.toList = true := Eq.refl true

private def vertices915 : Vector code915.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code915.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code915.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code915.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code915.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code915.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code915.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code915.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code915.extra 4))⟩]

private def edges915 : List (code915.Vertex × code915.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code915.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code915.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code915.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code915.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code915.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code915.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code915.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code915.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code915.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code915.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code915.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code915.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code915.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code915.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code915.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code915.extra 4))⟩, Sum.inl 3)]

private theorem increasing915 : MostafaCompact.increasing (vertices915.toList.map (vertexKey code915)) = true := Eq.refl true

private theorem verticesChecked915 : (letI := codeOrder code915; vertexVector code915.Vertex) = vertices915 :=
  vertexVector_of_increasing code915 vertices915 increasing915

private theorem edgesChecked915 : ((orderedEdges code915) == edges915) = true := Eq.refl true

private theorem adjRaw915 : ((predecessorsFrom code915 vertices915 edges915).toList == adj915.toList) = true := Eq.refl true

private theorem adjChecked915 : (letI := codeOrder code915; indexedPredecessors code915.graph) = adj915 := by
  rw [← predecessorsFrom_eq, verticesChecked915, beq_iff_eq.mp edgesChecked915]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw915)

private theorem serial915 : serialCode code915 = [17, 290, 306, 560, 563] := Eq.refl [17, 290, 306, 560, 563]

private theorem decoded915 : decodeKey 4 [17, 290, 306, 560, 563] = some code915 := by
  rw [← serial915]
  exact decodeKey_serial code915 (by decide) (by decide +kernel)

private def code916 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 2, 1, 2].get⟩

private def adj916 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [6, 9, 10], [2, 6], [8, 9, 11], [3, 4], [2, 8], [5, 7], [3, 5], [3, 11], [5, 10]]

private def witness916 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (5, 1), (4, 1), (3, 1), (4, 1), (6, 2), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (5, 2), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (4, 2), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (4, 2), (2, 1), (2, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (4, 2), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled916 : Vector Nat 12 := #v[0, 20, 45, 27, 25, 27, 25, 25, 25, 9, 6, 6]

private theorem bfs916 : bfsCheck 12 (adjData adj916) (witnessData witness916) = true := Eq.refl true

private theorem scores916 : scoresCheck 12 2 (witnessData witness916) scaled916.toList = true := Eq.refl true

private theorem margin916 : marginCheck 12 (adjData adj916) scaled916.toList = true := Eq.refl true

private def vertices916 : Vector code916.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code916.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code916.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code916.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code916.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code916.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code916.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code916.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code916.extra 4))⟩]

private def edges916 : List (code916.Vertex × code916.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code916.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code916.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code916.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code916.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code916.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code916.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code916.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code916.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code916.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code916.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code916.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code916.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code916.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code916.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code916.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code916.extra 4))⟩, Sum.inl 3)]

private theorem increasing916 : MostafaCompact.increasing (vertices916.toList.map (vertexKey code916)) = true := Eq.refl true

private theorem verticesChecked916 : (letI := codeOrder code916; vertexVector code916.Vertex) = vertices916 :=
  vertexVector_of_increasing code916 vertices916 increasing916

private theorem edgesChecked916 : ((orderedEdges code916) == edges916) = true := Eq.refl true

private theorem adjRaw916 : ((predecessorsFrom code916 vertices916 edges916).toList == adj916.toList) = true := Eq.refl true

private theorem adjChecked916 : (letI := codeOrder code916; indexedPredecessors code916.graph) = adj916 := by
  rw [← predecessorsFrom_eq, verticesChecked916, beq_iff_eq.mp edgesChecked916]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw916)

private theorem serial916 : serialCode code916 = [17, 290, 306, 561, 562] := Eq.refl [17, 290, 306, 561, 562]

private theorem decoded916 : decodeKey 4 [17, 290, 306, 561, 562] = some code916 := by
  rw [← serial916]
  exact decodeKey_serial code916 (by decide) (by decide +kernel)

private def code917 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 0, 2].get⟩

private def adj917 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 10], [2, 6], [3, 9, 11], [3, 4], [2, 8], [7, 9], [5, 8], [3, 11], [5, 10]]

private def witness917 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 2), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 3)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 2), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 3)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 3)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 2)], #v[(6, 2), (5, 2), (4, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 2)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 3), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 2), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 2), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (2, 1), (5, 3), (4, 2), (3, 2), (0, 1), (1, 1)], #v[(7, 3), (6, 3), (5, 3), (2, 2), (4, 2), (1, 1), (3, 2), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled917 : Vector Nat 12 := #v[0, 60, 137, 100, 89, 82, 89, 63, 61, 61, 15, 11]

private theorem bfs917 : bfsCheck 12 (adjData adj917) (witnessData witness917) = true := Eq.refl true

private theorem scores917 : scoresCheck 12 6 (witnessData witness917) scaled917.toList = true := Eq.refl true

private theorem margin917 : marginCheck 12 (adjData adj917) scaled917.toList = true := Eq.refl true

private def vertices917 : Vector code917.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code917.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code917.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code917.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code917.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code917.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code917.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code917.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code917.extra 4))⟩]

private def edges917 : List (code917.Vertex × code917.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code917.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code917.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code917.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code917.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code917.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code917.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code917.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code917.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code917.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code917.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code917.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code917.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code917.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code917.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code917.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code917.extra 4))⟩, Sum.inl 3)]

private theorem increasing917 : MostafaCompact.increasing (vertices917.toList.map (vertexKey code917)) = true := Eq.refl true

private theorem verticesChecked917 : (letI := codeOrder code917; vertexVector code917.Vertex) = vertices917 :=
  vertexVector_of_increasing code917 vertices917 increasing917

private theorem edgesChecked917 : ((orderedEdges code917) == edges917) = true := Eq.refl true

private theorem adjRaw917 : ((predecessorsFrom code917 vertices917 edges917).toList == adj917.toList) = true := Eq.refl true

private theorem adjChecked917 : (letI := codeOrder code917; indexedPredecessors code917.graph) = adj917 := by
  rw [← predecessorsFrom_eq, verticesChecked917, beq_iff_eq.mp edgesChecked917]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw917)

private theorem serial917 : serialCode code917 = [17, 290, 307, 560, 562] := Eq.refl [17, 290, 307, 560, 562]

private theorem decoded917 : decodeKey 4 [17, 290, 307, 560, 562] = some code917 := by
  rw [← serial917]
  exact decodeKey_serial code917 (by decide) (by decide +kernel)

private def code918 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 3, 1, 1].get⟩

private def adj918 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [6, 10, 11], [2, 6], [9, 10, 11], [3, 4], [2, 8], [7, 9], [5, 8], [3, 5], [3, 5]]

private def witness918 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (2, 2), (1, 1), (4, 1), (4, 2), (3, 2), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (4, 2), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 2), (4, 2), (0, 1), (3, 2), (3, 1), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (0, 1), (3, 1), (4, 1), (4, 2), (2, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 2), (4, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (2, 2), (0, 1)]]

private def scaled918 : Vector Nat 12 := #v[0, 20, 48, 27, 30, 19, 28, 24, 22, 20, 6, 6]

private theorem bfs918 : bfsCheck 12 (adjData adj918) (witnessData witness918) = true := Eq.refl true

private theorem scores918 : scoresCheck 12 2 (witnessData witness918) scaled918.toList = true := Eq.refl true

private theorem margin918 : marginCheck 12 (adjData adj918) scaled918.toList = true := Eq.refl true

private def vertices918 : Vector code918.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code918.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code918.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code918.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code918.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code918.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code918.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code918.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code918.extra 4))⟩]

private def edges918 : List (code918.Vertex × code918.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code918.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code918.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code918.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code918.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code918.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code918.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code918.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code918.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code918.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code918.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code918.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code918.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code918.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code918.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code918.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code918.extra 4))⟩, Sum.inl 3)]

private theorem increasing918 : MostafaCompact.increasing (vertices918.toList.map (vertexKey code918)) = true := Eq.refl true

private theorem verticesChecked918 : (letI := codeOrder code918; vertexVector code918.Vertex) = vertices918 :=
  vertexVector_of_increasing code918 vertices918 increasing918

private theorem edgesChecked918 : ((orderedEdges code918) == edges918) = true := Eq.refl true

private theorem adjRaw918 : ((predecessorsFrom code918 vertices918 edges918).toList == adj918.toList) = true := Eq.refl true

private theorem adjChecked918 : (letI := codeOrder code918; indexedPredecessors code918.graph) = adj918 := by
  rw [← predecessorsFrom_eq, verticesChecked918, beq_iff_eq.mp edgesChecked918]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw918)

private theorem serial918 : serialCode code918 = [17, 290, 307, 561, 561] := Eq.refl [17, 290, 307, 561, 561]

private theorem decoded918 : decodeKey 4 [17, 290, 307, 561, 561] = some code918 := by
  rw [← serial918]
  exact decodeKey_serial code918 (by decide) (by decide +kernel)

private def code919 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 2, 4, 0, 1].get⟩

private def adj919 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 7], [5, 6, 11], [2, 6], [3, 10, 11], [3, 4], [2, 8], [7, 9], [8, 10], [5, 9], [3, 5]]

private def witness919 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 1), (3, 1), (6, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (2, 1), (4, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled919 : Vector Nat 12 := #v[0, 20, 49, 27, 31, 19, 29, 24, 21, 19, 17, 0]

private theorem bfs919 : bfsCheck 12 (adjData adj919) (witnessData witness919) = true := Eq.refl true

private theorem scores919 : scoresCheck 12 2 (witnessData witness919) scaled919.toList = true := Eq.refl true

private theorem margin919 : marginCheck 12 (adjData adj919) scaled919.toList = true := Eq.refl true

private def vertices919 : Vector code919.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code919.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code919.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code919.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code919.extra 4))⟩]

private def edges919 : List (code919.Vertex × code919.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code919.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code919.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code919.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code919.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code919.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code919.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code919.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code919.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code919.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code919.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code919.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code919.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code919.extra 4))⟩, Sum.inl 3)]

private theorem increasing919 : MostafaCompact.increasing (vertices919.toList.map (vertexKey code919)) = true := Eq.refl true

private theorem verticesChecked919 : (letI := codeOrder code919; vertexVector code919.Vertex) = vertices919 :=
  vertexVector_of_increasing code919 vertices919 increasing919

private theorem edgesChecked919 : ((orderedEdges code919) == edges919) = true := Eq.refl true

private theorem adjRaw919 : ((predecessorsFrom code919 vertices919 edges919).toList == adj919.toList) = true := Eq.refl true

private theorem adjChecked919 : (letI := codeOrder code919; indexedPredecessors code919.graph) = adj919 := by
  rw [← predecessorsFrom_eq, verticesChecked919, beq_iff_eq.mp edgesChecked919]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw919)

private theorem serial919 : serialCode code919 = [17, 290, 308, 560, 561] := Eq.refl [17, 290, 308, 560, 561]

private theorem decoded919 : decodeKey 4 [17, 290, 308, 560, 561] = some code919 := by
  rw [← serial919]
  exact decodeKey_serial code919 (by decide) (by decide +kernel)

private def code920 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[1, 3, 3, 0, 1].get⟩

private def adj920 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2], [1, 4, 8], [5, 7, 11], [2, 6], [3, 10, 11], [4, 7], [3, 6], [2, 9], [8, 10], [5, 9], [3, 5]]

private def witness920 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (6, 1), (3, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 1), (5, 1), (7, 2)], #v[(1, 1), (0, 1), (1, 1), (5, 1), (2, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (4, 1), (6, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 1), (1, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (5, 2)], #v[(6, 1), (5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (1, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 2), (6, 2), (5, 2), (1, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled920 : Vector Nat 12 := #v[0, 20, 48, 21, 27, 21, 25, 23, 27, 25, 23, 0]

private theorem bfs920 : bfsCheck 12 (adjData adj920) (witnessData witness920) = true := Eq.refl true

private theorem scores920 : scoresCheck 12 2 (witnessData witness920) scaled920.toList = true := Eq.refl true

private theorem margin920 : marginCheck 12 (adjData adj920) scaled920.toList = true := Eq.refl true

private def vertices920 : Vector code920.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code920.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code920.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code920.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code920.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code920.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code920.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code920.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code920.extra 4))⟩]

private def edges920 : List (code920.Vertex × code920.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code920.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code920.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code920.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code920.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code920.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code920.extra 1))⟩, Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code920.extra 1))⟩), (Sum.inr ⟨1, (⟨2, by decide⟩ : Fin (code920.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code920.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code920.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code920.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code920.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code920.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code920.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code920.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code920.extra 4))⟩, Sum.inl 3)]

private theorem increasing920 : MostafaCompact.increasing (vertices920.toList.map (vertexKey code920)) = true := Eq.refl true

private theorem verticesChecked920 : (letI := codeOrder code920; vertexVector code920.Vertex) = vertices920 :=
  vertexVector_of_increasing code920 vertices920 increasing920

private theorem edgesChecked920 : ((orderedEdges code920) == edges920) = true := Eq.refl true

private theorem adjRaw920 : ((predecessorsFrom code920 vertices920 edges920).toList == adj920.toList) = true := Eq.refl true

private theorem adjChecked920 : (letI := codeOrder code920; indexedPredecessors code920.graph) = adj920 := by
  rw [← predecessorsFrom_eq, verticesChecked920, beq_iff_eq.mp edgesChecked920]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw920)

private theorem serial920 : serialCode code920 = [17, 291, 307, 560, 561] := Eq.refl [17, 291, 307, 560, 561]

private theorem decoded920 : decodeKey 4 [17, 291, 307, 560, 561] = some code920 := by
  rw [← serial920]
  exact decodeKey_serial code920 (by decide) (by decide +kernel)

private def code921 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 0, 6].get⟩

private def adj921 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 5, 6], [2, 4, 11], [4, 7], [6, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness921 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled921 : Vector Nat 12 := #v[0, 20, 48, 36, 33, 33, 25, 17, 9, 9, 17, 25]

private theorem bfs921 : bfsCheck 12 (adjData adj921) (witnessData witness921) = true := Eq.refl true

private theorem scores921 : scoresCheck 12 2 (witnessData witness921) scaled921.toList = true := Eq.refl true

private theorem margin921 : marginCheck 12 (adjData adj921) scaled921.toList = true := Eq.refl true

private def vertices921 : Vector code921.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code921.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code921.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code921.extra 4))⟩]

private def edges921 : List (code921.Vertex × code921.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code921.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code921.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code921.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code921.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code921.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code921.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code921.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code921.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code921.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code921.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code921.extra 4))⟩, Sum.inl 3)]

private theorem increasing921 : MostafaCompact.increasing (vertices921.toList.map (vertexKey code921)) = true := Eq.refl true

private theorem verticesChecked921 : (letI := codeOrder code921; vertexVector code921.Vertex) = vertices921 :=
  vertexVector_of_increasing code921 vertices921 increasing921

private theorem edgesChecked921 : ((orderedEdges code921) == edges921) = true := Eq.refl true

private theorem adjRaw921 : ((predecessorsFrom code921 vertices921 edges921).toList == adj921.toList) = true := Eq.refl true

private theorem adjChecked921 : (letI := codeOrder code921; indexedPredecessors code921.graph) = adj921 := by
  rw [← predecessorsFrom_eq, verticesChecked921, beq_iff_eq.mp edgesChecked921]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw921)

private theorem serial921 : serialCode code921 = [18, 288, 304, 560, 566] := Eq.refl [18, 288, 304, 560, 566]

private theorem decoded921 : decodeKey 4 [18, 288, 304, 560, 566] = some code921 := by
  rw [← serial921]
  exact decodeKey_serial code921 (by decide) (by decide +kernel)

private def code922 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 1, 5].get⟩

private def adj922 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 7], [2, 6, 11], [4, 5], [4, 8], [7, 9], [8, 10], [9, 11], [5, 10]]

private def witness922 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 2), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 3), (3, 2)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (0, 1), (1, 1), (3, 2), (4, 3), (3, 1), (2, 1), (1, 1)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 3)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (4, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 2), (5, 2), (3, 1), (3, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (4, 3), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 2), (1, 1), (2, 1), (4, 3), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled922 : Vector Nat 12 := #v[0, 60, 159, 108, 101, 101, 15, 63, 37, 24, 37, 63]

private theorem bfs922 : bfsCheck 12 (adjData adj922) (witnessData witness922) = true := Eq.refl true

private theorem scores922 : scoresCheck 12 6 (witnessData witness922) scaled922.toList = true := Eq.refl true

private theorem margin922 : marginCheck 12 (adjData adj922) scaled922.toList = true := Eq.refl true

private def vertices922 : Vector code922.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code922.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code922.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code922.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code922.extra 4))⟩]

private def edges922 : List (code922.Vertex × code922.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code922.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code922.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code922.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code922.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code922.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code922.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code922.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code922.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code922.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code922.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code922.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code922.extra 4))⟩, Sum.inl 3)]

private theorem increasing922 : MostafaCompact.increasing (vertices922.toList.map (vertexKey code922)) = true := Eq.refl true

private theorem verticesChecked922 : (letI := codeOrder code922; vertexVector code922.Vertex) = vertices922 :=
  vertexVector_of_increasing code922 vertices922 increasing922

private theorem edgesChecked922 : ((orderedEdges code922) == edges922) = true := Eq.refl true

private theorem adjRaw922 : ((predecessorsFrom code922 vertices922 edges922).toList == adj922.toList) = true := Eq.refl true

private theorem adjChecked922 : (letI := codeOrder code922; indexedPredecessors code922.graph) = adj922 := by
  rw [← predecessorsFrom_eq, verticesChecked922, beq_iff_eq.mp edgesChecked922]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw922)

private theorem serial922 : serialCode code922 = [18, 288, 304, 561, 565] := Eq.refl [18, 288, 304, 561, 565]

private theorem decoded922 : decodeKey 4 [18, 288, 304, 561, 565] = some code922 := by
  rw [← serial922]
  exact decodeKey_serial code922 (by decide) (by decide +kernel)

private def code923 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[2, 0, 0, 2, 4].get⟩

private def adj923 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 5], [1, 2], [2, 6, 8], [2, 7, 11], [4, 7], [5, 6], [4, 9], [8, 10], [9, 11], [5, 10]]

private def witness923 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (4, 1), (5, 1), (5, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled923 : Vector Nat 12 := #v[0, 20, 54, 36, 34, 34, 5, 5, 16, 7, 7, 16]

private theorem bfs923 : bfsCheck 12 (adjData adj923) (witnessData witness923) = true := Eq.refl true

private theorem scores923 : scoresCheck 12 2 (witnessData witness923) scaled923.toList = true := Eq.refl true

private theorem margin923 : marginCheck 12 (adjData adj923) scaled923.toList = true := Eq.refl true

private def vertices923 : Vector code923.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code923.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code923.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code923.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code923.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code923.extra 4))⟩]

private def edges923 : List (code923.Vertex × code923.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code923.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code923.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code923.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code923.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code923.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code923.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code923.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code923.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code923.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code923.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code923.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code923.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code923.extra 4))⟩, Sum.inl 3)]

private theorem increasing923 : MostafaCompact.increasing (vertices923.toList.map (vertexKey code923)) = true := Eq.refl true

private theorem verticesChecked923 : (letI := codeOrder code923; vertexVector code923.Vertex) = vertices923 :=
  vertexVector_of_increasing code923 vertices923 increasing923

private theorem edgesChecked923 : ((orderedEdges code923) == edges923) = true := Eq.refl true

private theorem adjRaw923 : ((predecessorsFrom code923 vertices923 edges923).toList == adj923.toList) = true := Eq.refl true

private theorem adjChecked923 : (letI := codeOrder code923; indexedPredecessors code923.graph) = adj923 := by
  rw [← predecessorsFrom_eq, verticesChecked923, beq_iff_eq.mp edgesChecked923]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw923)

private theorem serial923 : serialCode code923 = [18, 288, 304, 562, 564] := Eq.refl [18, 288, 304, 562, 564]

private theorem decoded923 : decodeKey 4 [18, 288, 304, 562, 564] = some code923 := by
  rw [← serial923]
  exact decodeKey_serial code923 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 912).take 12 = [[17, 289, 308, 560, 562], [17, 289, 308, 561, 561], [17, 289, 309, 560, 561], [17, 290, 306, 560, 563], [17, 290, 306, 561, 562], [17, 290, 307, 560, 562], [17, 290, 307, 561, 561], [17, 290, 308, 560, 561], [17, 291, 307, 560, 561], [18, 288, 304, 560, 566], [18, 288, 304, 561, 565], [18, 288, 304, 562, 564]] :=
  Eq.refl [[17, 289, 308, 560, 562], [17, 289, 308, 561, 561], [17, 289, 309, 560, 561], [17, 290, 306, 560, 563], [17, 290, 306, 561, 562], [17, 290, 307, 560, 562], [17, 290, 307, 561, 561], [17, 290, 308, 560, 561], [17, 291, 307, 560, 561], [18, 288, 304, 560, 566], [18, 288, 304, 561, 565], [18, 288, 304, 562, 564]]

theorem slice912 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 912 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded912 (MostafaFinal.strict_of_compact code912 adj912 witness912
    scaled912 6 adjChecked912.symm bfs912 scores912 margin912)
  (scoresOn_cons decoded913 (MostafaFinal.strict_of_compact code913 adj913 witness913
    scaled913 2 adjChecked913.symm bfs913 scores913 margin913)
  (scoresOn_cons decoded914 (MostafaFinal.strict_of_compact code914 adj914 witness914
    scaled914 2 adjChecked914.symm bfs914 scores914 margin914)
  (scoresOn_cons decoded915 (MostafaFinal.strict_of_compact code915 adj915 witness915
    scaled915 2 adjChecked915.symm bfs915 scores915 margin915)
  (scoresOn_cons decoded916 (MostafaFinal.strict_of_compact code916 adj916 witness916
    scaled916 2 adjChecked916.symm bfs916 scores916 margin916)
  (scoresOn_cons decoded917 (MostafaFinal.strict_of_compact code917 adj917 witness917
    scaled917 6 adjChecked917.symm bfs917 scores917 margin917)
  (scoresOn_cons decoded918 (MostafaFinal.strict_of_compact code918 adj918 witness918
    scaled918 2 adjChecked918.symm bfs918 scores918 margin918)
  (scoresOn_cons decoded919 (MostafaFinal.strict_of_compact code919 adj919 witness919
    scaled919 2 adjChecked919.symm bfs919 scores919 margin919)
  (scoresOn_cons decoded920 (MostafaFinal.strict_of_compact code920 adj920 witness920
    scaled920 2 adjChecked920.symm bfs920 scores920 margin920)
  (scoresOn_cons decoded921 (MostafaFinal.strict_of_compact code921 adj921 witness921
    scaled921 2 adjChecked921.symm bfs921 scores921 margin921)
  (scoresOn_cons decoded922 (MostafaFinal.strict_of_compact code922 adj922 witness922
    scaled922 6 adjChecked922.symm bfs922 scores922 margin922)
  (scoresOn_cons decoded923 (MostafaFinal.strict_of_compact code923 adj923 witness923
    scaled923 2 adjChecked923.symm bfs923 scores923 margin923)
  (scoresOn_nil 4)))))))))))))

end Orbit4At912N12Extra
