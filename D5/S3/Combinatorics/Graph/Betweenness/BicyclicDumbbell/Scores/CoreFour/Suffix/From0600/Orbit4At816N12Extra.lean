/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At816N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 816 through 827. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At816N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code816 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 0, 2, 2].get⟩

private def adj816 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 6], [1, 6], [2, 7, 9], [2, 8, 10], [2, 3], [4, 8], [5, 7], [4, 10], [5, 9]]

private def witness816 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (5, 1), (3, 1), (6, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (4, 1), (2, 1), (5, 1), (5, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (1, 1), (4, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (0, 1), (3, 1), (3, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 2), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled816 : Vector Nat 11 := #v[0, 18, 50, 32, 24, 24, 42, 3, 3, 3, 3]

private theorem bfs816 : bfsCheck 11 (adjData adj816) (witnessData witness816) = true := Eq.refl true

private theorem scores816 : scoresCheck 11 2 (witnessData witness816) scaled816.toList = true := Eq.refl true

private theorem margin816 : marginCheck 11 (adjData adj816) scaled816.toList = true := Eq.refl true

private def vertices816 : Vector code816.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code816.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code816.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code816.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code816.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code816.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code816.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code816.extra 4))⟩]

private def edges816 : List (code816.Vertex × code816.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code816.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code816.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code816.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code816.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code816.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code816.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code816.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code816.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code816.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code816.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code816.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code816.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code816.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code816.extra 4))⟩, Sum.inl 3)]

private theorem increasing816 : MostafaCompact.increasing (vertices816.toList.map (vertexKey code816)) = true := Eq.refl true

private theorem verticesChecked816 : (letI := codeOrder code816; vertexVector code816.Vertex) = vertices816 :=
  vertexVector_of_increasing code816 vertices816 increasing816

private theorem edgesChecked816 : ((orderedEdges code816) == edges816) = true := Eq.refl true

private theorem adjRaw816 : ((predecessorsFrom code816 vertices816 edges816).toList == adj816.toList) = true := Eq.refl true

private theorem adjChecked816 : (letI := codeOrder code816; indexedPredecessors code816.graph) = adj816 := by
  rw [← predecessorsFrom_eq, verticesChecked816, beq_iff_eq.mp edgesChecked816]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw816)

private theorem serial816 : serialCode code816 = [19, 288, 304, 562, 562] := Eq.refl [19, 288, 304, 562, 562]

private theorem decoded816 : decodeKey 4 [19, 288, 304, 562, 562] = some code816 := by
  rw [← serial816]
  exact decodeKey_serial code816 (by decide) (by decide +kernel)

private def code817 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 0, 3].get⟩

private def adj817 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 8], [4, 7, 10], [2, 3], [2, 5], [4, 9], [8, 10], [5, 9]]

private def witness817 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 2), (3, 1), (5, 1), (6, 1), (7, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 2), (2, 1), (4, 1), (5, 1), (6, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (1, 1), (3, 1), (4, 1), (5, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 2), (1, 1), (2, 1), (2, 1)], #v[(6, 2), (5, 2), (2, 2), (4, 2), (1, 1), (0, 1), (3, 2), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (0, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 2), (1, 1), (2, 1), (0, 1), (3, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled817 : Vector Nat 11 := #v[0, 18, 50, 32, 34, 18, 42, 10, 12, 2, 4]

private theorem bfs817 : bfsCheck 11 (adjData adj817) (witnessData witness817) = true := Eq.refl true

private theorem scores817 : scoresCheck 11 2 (witnessData witness817) scaled817.toList = true := Eq.refl true

private theorem margin817 : marginCheck 11 (adjData adj817) scaled817.toList = true := Eq.refl true

private def vertices817 : Vector code817.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code817.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code817.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code817.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code817.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code817.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code817.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code817.extra 4))⟩]

private def edges817 : List (code817.Vertex × code817.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code817.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code817.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code817.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code817.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code817.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code817.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code817.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code817.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code817.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code817.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code817.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code817.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code817.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code817.extra 4))⟩, Sum.inl 3)]

private theorem increasing817 : MostafaCompact.increasing (vertices817.toList.map (vertexKey code817)) = true := Eq.refl true

private theorem verticesChecked817 : (letI := codeOrder code817; vertexVector code817.Vertex) = vertices817 :=
  vertexVector_of_increasing code817 vertices817 increasing817

private theorem edgesChecked817 : ((orderedEdges code817) == edges817) = true := Eq.refl true

private theorem adjRaw817 : ((predecessorsFrom code817 vertices817 edges817).toList == adj817.toList) = true := Eq.refl true

private theorem adjChecked817 : (letI := codeOrder code817; indexedPredecessors code817.graph) = adj817 := by
  rw [← predecessorsFrom_eq, verticesChecked817, beq_iff_eq.mp edgesChecked817]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw817)

private theorem serial817 : serialCode code817 = [19, 288, 305, 560, 563] := Eq.refl [19, 288, 305, 560, 563]

private theorem decoded817 : decodeKey 4 [19, 288, 305, 560, 563] = some code817 := by
  rw [← serial817]
  exact decodeKey_serial code817 (by decide) (by decide +kernel)

private def code818 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 1, 1, 2].get⟩

private def adj818 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 8, 9], [7, 8, 10], [2, 3], [2, 5], [4, 5], [4, 10], [5, 9]]

private def witness818 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled818 : Vector Nat 11 := #v[0, 18, 51, 32, 28, 12, 42, 15, 2, 7, 3]

private theorem bfs818 : bfsCheck 11 (adjData adj818) (witnessData witness818) = true := Eq.refl true

private theorem scores818 : scoresCheck 11 2 (witnessData witness818) scaled818.toList = true := Eq.refl true

private theorem margin818 : marginCheck 11 (adjData adj818) scaled818.toList = true := Eq.refl true

private def vertices818 : Vector code818.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code818.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code818.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code818.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code818.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code818.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code818.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code818.extra 4))⟩]

private def edges818 : List (code818.Vertex × code818.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code818.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code818.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code818.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code818.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code818.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code818.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code818.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code818.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code818.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code818.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code818.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code818.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code818.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code818.extra 4))⟩, Sum.inl 3)]

private theorem increasing818 : MostafaCompact.increasing (vertices818.toList.map (vertexKey code818)) = true := Eq.refl true

private theorem verticesChecked818 : (letI := codeOrder code818; vertexVector code818.Vertex) = vertices818 :=
  vertexVector_of_increasing code818 vertices818 increasing818

private theorem edgesChecked818 : ((orderedEdges code818) == edges818) = true := Eq.refl true

private theorem adjRaw818 : ((predecessorsFrom code818 vertices818 edges818).toList == adj818.toList) = true := Eq.refl true

private theorem adjChecked818 : (letI := codeOrder code818; indexedPredecessors code818.graph) = adj818 := by
  rw [← predecessorsFrom_eq, verticesChecked818, beq_iff_eq.mp edgesChecked818]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw818)

private theorem serial818 : serialCode code818 = [19, 288, 305, 561, 562] := Eq.refl [19, 288, 305, 561, 562]

private theorem decoded818 : decodeKey 4 [19, 288, 305, 561, 562] = some code818 := by
  rw [← serial818]
  exact decodeKey_serial code818 (by decide) (by decide +kernel)

private def code819 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 0, 2].get⟩

private def adj819 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 9], [4, 8, 10], [2, 3], [2, 8], [5, 7], [4, 10], [5, 9]]

private def witness819 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (6, 1), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (5, 1), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (5, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 2), (3, 1), (3, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled819 : Vector Nat 11 := #v[0, 18, 52, 32, 34, 14, 42, 10, 4, 6, 2]

private theorem bfs819 : bfsCheck 11 (adjData adj819) (witnessData witness819) = true := Eq.refl true

private theorem scores819 : scoresCheck 11 2 (witnessData witness819) scaled819.toList = true := Eq.refl true

private theorem margin819 : marginCheck 11 (adjData adj819) scaled819.toList = true := Eq.refl true

private def vertices819 : Vector code819.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code819.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code819.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code819.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code819.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code819.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code819.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code819.extra 4))⟩]

private def edges819 : List (code819.Vertex × code819.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code819.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code819.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code819.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code819.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code819.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code819.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code819.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code819.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code819.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code819.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code819.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code819.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code819.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code819.extra 4))⟩, Sum.inl 3)]

private theorem increasing819 : MostafaCompact.increasing (vertices819.toList.map (vertexKey code819)) = true := Eq.refl true

private theorem verticesChecked819 : (letI := codeOrder code819; vertexVector code819.Vertex) = vertices819 :=
  vertexVector_of_increasing code819 vertices819 increasing819

private theorem edgesChecked819 : ((orderedEdges code819) == edges819) = true := Eq.refl true

private theorem adjRaw819 : ((predecessorsFrom code819 vertices819 edges819).toList == adj819.toList) = true := Eq.refl true

private theorem adjChecked819 : (letI := codeOrder code819; indexedPredecessors code819.graph) = adj819 := by
  rw [← predecessorsFrom_eq, verticesChecked819, beq_iff_eq.mp edgesChecked819]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw819)

private theorem serial819 : serialCode code819 = [19, 288, 306, 560, 562] := Eq.refl [19, 288, 306, 560, 562]

private theorem decoded819 : decodeKey 4 [19, 288, 306, 560, 562] = some code819 := by
  rw [← serial819]
  exact decodeKey_serial code819 (by decide) (by decide +kernel)

private def code820 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 2, 1, 1].get⟩

private def adj820 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 9, 10], [8, 9, 10], [2, 3], [2, 8], [5, 7], [4, 5], [4, 5]]

private def witness820 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (7, 3), (3, 1), (5, 1), (6, 1), (6, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (6, 3), (2, 1), (4, 1), (5, 1), (5, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (3, 3), (1, 1), (1, 1), (2, 1), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (5, 3), (1, 1), (3, 1), (4, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 2), (2, 1), (2, 1), (3, 3), (1, 1), (1, 1)], #v[(7, 3), (6, 3), (3, 3), (5, 3), (2, 2), (0, 1), (4, 3), (2, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 3), (0, 1), (2, 1), (3, 1), (3, 1), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 3), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (2, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 2), (0, 1)]]

private def scaled820 : Vector Nat 11 := #v[0, 54, 158, 96, 89, 25, 126, 42, 22, 15, 15]

private theorem bfs820 : bfsCheck 11 (adjData adj820) (witnessData witness820) = true := Eq.refl true

private theorem scores820 : scoresCheck 11 6 (witnessData witness820) scaled820.toList = true := Eq.refl true

private theorem margin820 : marginCheck 11 (adjData adj820) scaled820.toList = true := Eq.refl true

private def vertices820 : Vector code820.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code820.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code820.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code820.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code820.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code820.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code820.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code820.extra 4))⟩]

private def edges820 : List (code820.Vertex × code820.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code820.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code820.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code820.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code820.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code820.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code820.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code820.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code820.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code820.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code820.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code820.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code820.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code820.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code820.extra 4))⟩, Sum.inl 3)]

private theorem increasing820 : MostafaCompact.increasing (vertices820.toList.map (vertexKey code820)) = true := Eq.refl true

private theorem verticesChecked820 : (letI := codeOrder code820; vertexVector code820.Vertex) = vertices820 :=
  vertexVector_of_increasing code820 vertices820 increasing820

private theorem edgesChecked820 : ((orderedEdges code820) == edges820) = true := Eq.refl true

private theorem adjRaw820 : ((predecessorsFrom code820 vertices820 edges820).toList == adj820.toList) = true := Eq.refl true

private theorem adjChecked820 : (letI := codeOrder code820; indexedPredecessors code820.graph) = adj820 := by
  rw [← predecessorsFrom_eq, verticesChecked820, beq_iff_eq.mp edgesChecked820]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw820)

private theorem serial820 : serialCode code820 = [19, 288, 306, 561, 561] := Eq.refl [19, 288, 306, 561, 561]

private theorem decoded820 : decodeKey 4 [19, 288, 306, 561, 561] = some code820 := by
  rw [← serial820]
  exact decodeKey_serial code820 (by decide) (by decide +kernel)

private def code821 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 0, 3, 0, 1].get⟩

private def adj821 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 6, 7], [1, 6], [2, 5, 10], [4, 9, 10], [2, 3], [2, 8], [7, 9], [5, 8], [4, 5]]

private def witness821 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (6, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (5, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 2), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (3, 2), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (1, 1), (0, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (1, 1), (3, 1), (3, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled821 : Vector Nat 11 := #v[0, 18, 54, 32, 28, 12, 42, 16, 8, 6, 0]

private theorem bfs821 : bfsCheck 11 (adjData adj821) (witnessData witness821) = true := Eq.refl true

private theorem scores821 : scoresCheck 11 2 (witnessData witness821) scaled821.toList = true := Eq.refl true

private theorem margin821 : marginCheck 11 (adjData adj821) scaled821.toList = true := Eq.refl true

private def vertices821 : Vector code821.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code821.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code821.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code821.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code821.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code821.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code821.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code821.extra 4))⟩]

private def edges821 : List (code821.Vertex × code821.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code821.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code821.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code821.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code821.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code821.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code821.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code821.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code821.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code821.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code821.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code821.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code821.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code821.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code821.extra 4))⟩, Sum.inl 3)]

private theorem increasing821 : MostafaCompact.increasing (vertices821.toList.map (vertexKey code821)) = true := Eq.refl true

private theorem verticesChecked821 : (letI := codeOrder code821; vertexVector code821.Vertex) = vertices821 :=
  vertexVector_of_increasing code821 vertices821 increasing821

private theorem edgesChecked821 : ((orderedEdges code821) == edges821) = true := Eq.refl true

private theorem adjRaw821 : ((predecessorsFrom code821 vertices821 edges821).toList == adj821.toList) = true := Eq.refl true

private theorem adjChecked821 : (letI := codeOrder code821; indexedPredecessors code821.graph) = adj821 := by
  rw [← predecessorsFrom_eq, verticesChecked821, beq_iff_eq.mp edgesChecked821]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw821)

private theorem serial821 : serialCode code821 = [19, 288, 307, 560, 561] := Eq.refl [19, 288, 307, 560, 561]

private theorem decoded821 : decodeKey 4 [19, 288, 307, 560, 561] = some code821 := by
  rw [← serial821]
  exact decodeKey_serial code821 (by decide) (by decide +kernel)

private def code822 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 0, 2].get⟩

private def adj822 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 9], [2, 4], [4, 8, 10], [2, 3], [2, 6], [4, 10], [6, 9]]

private def witness822 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (2, 1), (3, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (2, 2), (4, 1), (3, 2), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 2), (3, 2), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled822 : Vector Nat 11 := #v[0, 18, 50, 32, 18, 20, 18, 42, 20, 2, 2]

private theorem bfs822 : bfsCheck 11 (adjData adj822) (witnessData witness822) = true := Eq.refl true

private theorem scores822 : scoresCheck 11 2 (witnessData witness822) scaled822.toList = true := Eq.refl true

private theorem margin822 : marginCheck 11 (adjData adj822) scaled822.toList = true := Eq.refl true

private def vertices822 : Vector code822.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code822.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code822.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code822.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code822.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code822.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code822.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code822.extra 4))⟩]

private def edges822 : List (code822.Vertex × code822.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code822.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code822.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code822.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code822.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code822.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code822.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code822.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code822.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code822.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code822.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code822.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code822.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code822.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code822.extra 4))⟩, Sum.inl 3)]

private theorem increasing822 : MostafaCompact.increasing (vertices822.toList.map (vertexKey code822)) = true := Eq.refl true

private theorem verticesChecked822 : (letI := codeOrder code822; vertexVector code822.Vertex) = vertices822 :=
  vertexVector_of_increasing code822 vertices822 increasing822

private theorem edgesChecked822 : ((orderedEdges code822) == edges822) = true := Eq.refl true

private theorem adjRaw822 : ((predecessorsFrom code822 vertices822 edges822).toList == adj822.toList) = true := Eq.refl true

private theorem adjChecked822 : (letI := codeOrder code822; indexedPredecessors code822.graph) = adj822 := by
  rw [← predecessorsFrom_eq, verticesChecked822, beq_iff_eq.mp edgesChecked822]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw822)

private theorem serial822 : serialCode code822 = [19, 289, 305, 560, 562] := Eq.refl [19, 289, 305, 560, 562]

private theorem decoded822 : decodeKey 4 [19, 289, 305, 560, 562] = some code822 := by
  rw [← serial822]
  exact decodeKey_serial code822 (by decide) (by decide +kernel)

private def code823 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 1, 1, 1].get⟩

private def adj823 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 9, 10], [2, 4], [8, 9, 10], [2, 3], [2, 6], [4, 6], [4, 6]]

private def witness823 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (6, 1), (3, 1), (5, 1), (7, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (5, 1), (2, 1), (4, 1), (6, 2), (6, 2)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 2), (3, 2)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (4, 1), (1, 1), (3, 1), (5, 2), (5, 2)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 2), (3, 1), (3, 3), (1, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (3, 3), (2, 1), (2, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 2), (3, 3), (0, 1), (3, 1), (1, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (3, 1), (0, 1), (2, 1), (4, 2), (4, 2)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 3), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (0, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (1, 1), (4, 2), (2, 1), (2, 2), (0, 1)]]

private def scaled823 : Vector Nat 11 := #v[0, 54, 154, 96, 49, 62, 49, 126, 62, 7, 7]

private theorem bfs823 : bfsCheck 11 (adjData adj823) (witnessData witness823) = true := Eq.refl true

private theorem scores823 : scoresCheck 11 6 (witnessData witness823) scaled823.toList = true := Eq.refl true

private theorem margin823 : marginCheck 11 (adjData adj823) scaled823.toList = true := Eq.refl true

private def vertices823 : Vector code823.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code823.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code823.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code823.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code823.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code823.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code823.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code823.extra 4))⟩]

private def edges823 : List (code823.Vertex × code823.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code823.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code823.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code823.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code823.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code823.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code823.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code823.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code823.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code823.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code823.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code823.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code823.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code823.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code823.extra 4))⟩, Sum.inl 3)]

private theorem increasing823 : MostafaCompact.increasing (vertices823.toList.map (vertexKey code823)) = true := Eq.refl true

private theorem verticesChecked823 : (letI := codeOrder code823; vertexVector code823.Vertex) = vertices823 :=
  vertexVector_of_increasing code823 vertices823 increasing823

private theorem edgesChecked823 : ((orderedEdges code823) == edges823) = true := Eq.refl true

private theorem adjRaw823 : ((predecessorsFrom code823 vertices823 edges823).toList == adj823.toList) = true := Eq.refl true

private theorem adjChecked823 : (letI := codeOrder code823; indexedPredecessors code823.graph) = adj823 := by
  rw [← predecessorsFrom_eq, verticesChecked823, beq_iff_eq.mp edgesChecked823]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw823)

private theorem serial823 : serialCode code823 = [19, 289, 305, 561, 561] := Eq.refl [19, 289, 305, 561, 561]

private theorem decoded823 : decodeKey 4 [19, 289, 305, 561, 561] = some code823 := by
  rw [← serial823]
  exact decodeKey_serial code823 (by decide) (by decide +kernel)

private def code824 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[3, 1, 2, 0, 1].get⟩

private def adj824 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [5, 7, 8], [1, 7], [5, 6, 10], [2, 4], [4, 9, 10], [2, 3], [2, 9], [6, 8], [4, 6]]

private def witness824 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (5, 1), (7, 2), (3, 1), (5, 1), (6, 1), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (4, 1), (6, 2), (2, 1), (4, 1), (5, 1), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 1), (5, 2), (1, 1), (3, 1), (4, 1), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (1, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (2, 1), (1, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (3, 2), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (2, 1), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (0, 1)]]

private def scaled824 : Vector Nat 11 := #v[0, 18, 52, 32, 20, 26, 8, 42, 16, 10, 0]

private theorem bfs824 : bfsCheck 11 (adjData adj824) (witnessData witness824) = true := Eq.refl true

private theorem scores824 : scoresCheck 11 2 (witnessData witness824) scaled824.toList = true := Eq.refl true

private theorem margin824 : marginCheck 11 (adjData adj824) scaled824.toList = true := Eq.refl true

private def vertices824 : Vector code824.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code824.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code824.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code824.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code824.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code824.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code824.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code824.extra 4))⟩]

private def edges824 : List (code824.Vertex × code824.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code824.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code824.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code824.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code824.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code824.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code824.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code824.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code824.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code824.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code824.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code824.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code824.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code824.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code824.extra 4))⟩, Sum.inl 3)]

private theorem increasing824 : MostafaCompact.increasing (vertices824.toList.map (vertexKey code824)) = true := Eq.refl true

private theorem verticesChecked824 : (letI := codeOrder code824; vertexVector code824.Vertex) = vertices824 :=
  vertexVector_of_increasing code824 vertices824 increasing824

private theorem edgesChecked824 : ((orderedEdges code824) == edges824) = true := Eq.refl true

private theorem adjRaw824 : ((predecessorsFrom code824 vertices824 edges824).toList == adj824.toList) = true := Eq.refl true

private theorem adjChecked824 : (letI := codeOrder code824; indexedPredecessors code824.graph) = adj824 := by
  rw [← predecessorsFrom_eq, verticesChecked824, beq_iff_eq.mp edgesChecked824]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw824)

private theorem serial824 : serialCode code824 = [19, 289, 306, 560, 561] := Eq.refl [19, 289, 306, 560, 561]

private theorem decoded824 : decodeKey 4 [19, 289, 306, 560, 561] = some code824 := by
  rw [← serial824]
  exact decodeKey_serial code824 (by decide) (by decide +kernel)

private def code825 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 0, 3].get⟩

private def adj825 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 5, 8], [2, 4, 10], [3, 7], [2, 6], [4, 9], [8, 10], [5, 9]]

private def witness825 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (2, 1), (2, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled825 : Vector Nat 11 := #v[0, 18, 50, 32, 20, 20, 42, 48, 8, 2, 8]

private theorem bfs825 : bfsCheck 11 (adjData adj825) (witnessData witness825) = true := Eq.refl true

private theorem scores825 : scoresCheck 11 2 (witnessData witness825) scaled825.toList = true := Eq.refl true

private theorem margin825 : marginCheck 11 (adjData adj825) scaled825.toList = true := Eq.refl true

private def vertices825 : Vector code825.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code825.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code825.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code825.extra 4))⟩]

private def edges825 : List (code825.Vertex × code825.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code825.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code825.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code825.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code825.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code825.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code825.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code825.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code825.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code825.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code825.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code825.extra 4))⟩, Sum.inl 3)]

private theorem increasing825 : MostafaCompact.increasing (vertices825.toList.map (vertexKey code825)) = true := Eq.refl true

private theorem verticesChecked825 : (letI := codeOrder code825; vertexVector code825.Vertex) = vertices825 :=
  vertexVector_of_increasing code825 vertices825 increasing825

private theorem edgesChecked825 : ((orderedEdges code825) == edges825) = true := Eq.refl true

private theorem adjRaw825 : ((predecessorsFrom code825 vertices825 edges825).toList == adj825.toList) = true := Eq.refl true

private theorem adjChecked825 : (letI := codeOrder code825; indexedPredecessors code825.graph) = adj825 := by
  rw [← predecessorsFrom_eq, verticesChecked825, beq_iff_eq.mp edgesChecked825]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw825)

private theorem serial825 : serialCode code825 = [20, 288, 304, 560, 563] := Eq.refl [20, 288, 304, 560, 563]

private theorem decoded825 : decodeKey 4 [20, 288, 304, 560, 563] = some code825 := by
  rw [← serial825]
  exact decodeKey_serial code825 (by decide) (by decide +kernel)

private def code826 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 0, 1, 2].get⟩

private def adj826 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 5, 7], [1, 6], [2, 8, 9], [2, 8, 10], [3, 7], [2, 6], [4, 5], [4, 10], [5, 9]]

private def witness826 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (6, 1), (3, 1), (4, 1), (7, 2), (7, 1), (7, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (5, 1), (2, 1), (3, 1), (6, 2), (6, 1), (6, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (2, 1), (2, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (4, 1), (1, 1), (2, 1), (5, 2), (5, 1), (5, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (2, 2), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (4, 2), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 2), (3, 1), (3, 1)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (1, 1), (4, 2), (3, 2), (0, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (1, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled826 : Vector Nat 11 := #v[0, 18, 51, 32, 20, 20, 42, 48, 1, 2, 2]

private theorem bfs826 : bfsCheck 11 (adjData adj826) (witnessData witness826) = true := Eq.refl true

private theorem scores826 : scoresCheck 11 2 (witnessData witness826) scaled826.toList = true := Eq.refl true

private theorem margin826 : marginCheck 11 (adjData adj826) scaled826.toList = true := Eq.refl true

private def vertices826 : Vector code826.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code826.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code826.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code826.extra 4))⟩]

private def edges826 : List (code826.Vertex × code826.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code826.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code826.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code826.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code826.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code826.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code826.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code826.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code826.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code826.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code826.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code826.extra 4))⟩, Sum.inl 3)]

private theorem increasing826 : MostafaCompact.increasing (vertices826.toList.map (vertexKey code826)) = true := Eq.refl true

private theorem verticesChecked826 : (letI := codeOrder code826; vertexVector code826.Vertex) = vertices826 :=
  vertexVector_of_increasing code826 vertices826 increasing826

private theorem edgesChecked826 : ((orderedEdges code826) == edges826) = true := Eq.refl true

private theorem adjRaw826 : ((predecessorsFrom code826 vertices826 edges826).toList == adj826.toList) = true := Eq.refl true

private theorem adjChecked826 : (letI := codeOrder code826; indexedPredecessors code826.graph) = adj826 := by
  rw [← predecessorsFrom_eq, verticesChecked826, beq_iff_eq.mp edgesChecked826]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw826)

private theorem serial826 : serialCode code826 = [20, 288, 304, 561, 562] := Eq.refl [20, 288, 304, 561, 562]

private theorem decoded826 : decodeKey 4 [20, 288, 304, 561, 562] = some code826 := by
  rw [← serial826]
  exact decodeKey_serial code826 (by decide) (by decide +kernel)

private def code827 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[4, 0, 1, 0, 2].get⟩

private def adj827 : Vector (List (Fin 11)) 11 := #v[[1], [0, 3], [4, 7, 8], [1, 6], [2, 5, 9], [4, 7, 10], [3, 8], [2, 5], [2, 6], [4, 10], [5, 9]]

private def witness827 : Vector (Vector (ℕ × ℕ) 11) 11 := #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (6, 1), (7, 2), (3, 1), (6, 1), (4, 1), (7, 1), (8, 3)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (5, 1), (6, 2), (2, 1), (5, 1), (3, 1), (6, 1), (7, 3)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 3)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (4, 1), (5, 2), (1, 1), (4, 1), (2, 1), (5, 1), (6, 3)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (0, 1), (1, 1), (3, 1), (2, 2), (2, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (1, 1), (0, 1), (4, 2), (1, 1), (3, 2), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (0, 1), (3, 1), (1, 1), (4, 1), (5, 3)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 2), (1, 1), (3, 1), (0, 1), (2, 1), (3, 3), (2, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 2), (1, 1), (2, 1), (0, 1), (3, 1), (4, 3)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 2), (4, 1), (3, 3), (3, 1), (0, 1), (1, 1)], #v[(8, 3), (7, 3), (3, 3), (6, 3), (2, 2), (1, 1), (5, 3), (2, 1), (4, 3), (1, 1), (0, 1)]]

private def scaled827 : Vector Nat 11 := #v[0, 54, 155, 96, 85, 40, 126, 30, 144, 15, 5]

private theorem bfs827 : bfsCheck 11 (adjData adj827) (witnessData witness827) = true := Eq.refl true

private theorem scores827 : scoresCheck 11 6 (witnessData witness827) scaled827.toList = true := Eq.refl true

private theorem margin827 : marginCheck 11 (adjData adj827) scaled827.toList = true := Eq.refl true

private def vertices827 : Vector code827.Vertex 11 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code827.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code827.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code827.extra 4))⟩]

private def edges827 : List (code827.Vertex × code827.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code827.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code827.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code827.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code827.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code827.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code827.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code827.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code827.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code827.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code827.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code827.extra 4))⟩, Sum.inl 3)]

private theorem increasing827 : MostafaCompact.increasing (vertices827.toList.map (vertexKey code827)) = true := Eq.refl true

private theorem verticesChecked827 : (letI := codeOrder code827; vertexVector code827.Vertex) = vertices827 :=
  vertexVector_of_increasing code827 vertices827 increasing827

private theorem edgesChecked827 : ((orderedEdges code827) == edges827) = true := Eq.refl true

private theorem adjRaw827 : ((predecessorsFrom code827 vertices827 edges827).toList == adj827.toList) = true := Eq.refl true

private theorem adjChecked827 : (letI := codeOrder code827; indexedPredecessors code827.graph) = adj827 := by
  rw [← predecessorsFrom_eq, verticesChecked827, beq_iff_eq.mp edgesChecked827]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw827)

private theorem serial827 : serialCode code827 = [20, 288, 305, 560, 562] := Eq.refl [20, 288, 305, 560, 562]

private theorem decoded827 : decodeKey 4 [20, 288, 305, 560, 562] = some code827 := by
  rw [← serial827]
  exact decodeKey_serial code827 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 816).take 12 = [[19, 288, 304, 562, 562], [19, 288, 305, 560, 563], [19, 288, 305, 561, 562], [19, 288, 306, 560, 562], [19, 288, 306, 561, 561], [19, 288, 307, 560, 561], [19, 289, 305, 560, 562], [19, 289, 305, 561, 561], [19, 289, 306, 560, 561], [20, 288, 304, 560, 563], [20, 288, 304, 561, 562], [20, 288, 305, 560, 562]] :=
  Eq.refl [[19, 288, 304, 562, 562], [19, 288, 305, 560, 563], [19, 288, 305, 561, 562], [19, 288, 306, 560, 562], [19, 288, 306, 561, 561], [19, 288, 307, 560, 561], [19, 289, 305, 560, 562], [19, 289, 305, 561, 561], [19, 289, 306, 560, 561], [20, 288, 304, 560, 563], [20, 288, 304, 561, 562], [20, 288, 305, 560, 562]]

theorem slice816 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 816 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded816 (MostafaFinal.strict_of_compact code816 adj816 witness816
    scaled816 2 adjChecked816.symm bfs816 scores816 margin816)
  (scoresOn_cons decoded817 (MostafaFinal.strict_of_compact code817 adj817 witness817
    scaled817 2 adjChecked817.symm bfs817 scores817 margin817)
  (scoresOn_cons decoded818 (MostafaFinal.strict_of_compact code818 adj818 witness818
    scaled818 2 adjChecked818.symm bfs818 scores818 margin818)
  (scoresOn_cons decoded819 (MostafaFinal.strict_of_compact code819 adj819 witness819
    scaled819 2 adjChecked819.symm bfs819 scores819 margin819)
  (scoresOn_cons decoded820 (MostafaFinal.strict_of_compact code820 adj820 witness820
    scaled820 6 adjChecked820.symm bfs820 scores820 margin820)
  (scoresOn_cons decoded821 (MostafaFinal.strict_of_compact code821 adj821 witness821
    scaled821 2 adjChecked821.symm bfs821 scores821 margin821)
  (scoresOn_cons decoded822 (MostafaFinal.strict_of_compact code822 adj822 witness822
    scaled822 2 adjChecked822.symm bfs822 scores822 margin822)
  (scoresOn_cons decoded823 (MostafaFinal.strict_of_compact code823 adj823 witness823
    scaled823 6 adjChecked823.symm bfs823 scores823 margin823)
  (scoresOn_cons decoded824 (MostafaFinal.strict_of_compact code824 adj824 witness824
    scaled824 2 adjChecked824.symm bfs824 scores824 margin824)
  (scoresOn_cons decoded825 (MostafaFinal.strict_of_compact code825 adj825 witness825
    scaled825 2 adjChecked825.symm bfs825 scores825 margin825)
  (scoresOn_cons decoded826 (MostafaFinal.strict_of_compact code826 adj826 witness826
    scaled826 2 adjChecked826.symm bfs826 scores826 margin826)
  (scoresOn_cons decoded827 (MostafaFinal.strict_of_compact code827 adj827 witness827
    scaled827 6 adjChecked827.symm bfs827 scores827 margin827)
  (scoresOn_nil 4)))))))))))))

end Orbit4At816N12Extra
