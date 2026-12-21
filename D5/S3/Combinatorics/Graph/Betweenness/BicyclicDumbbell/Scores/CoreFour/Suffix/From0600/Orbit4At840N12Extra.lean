/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Suffix/From0600/Orbit4At840N12Extra
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/MostafaProblemThree
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Verify strict score margins for four-core representatives 840 through 851. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.CoreFour.Suffix.ScoreRanges
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scores.MostafaK4ExportAxis
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics MostafaCompact MostafaIndexedAdjacency
open MostafaFourCore

namespace Orbit4At840N12Extra

set_option maxRecDepth 40000
set_option maxHeartbeats 0

private def code840 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 0, 7].get⟩

private def adj840 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 5], [2, 4, 11], [1, 3], [2, 6], [5, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness840 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 2), (5, 2), (4, 2)], #v[(1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2), (3, 2)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 2), (2, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 2), (1, 1), (0, 1), (3, 2), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (4, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled840 : Vector Nat 12 := #v[0, 24, 42, 36, 8, 28, 22, 16, 12, 14, 20, 26]

private theorem bfs840 : bfsCheck 12 (adjData adj840) (witnessData witness840) = true := Eq.refl true

private theorem scores840 : scoresCheck 12 2 (witnessData witness840) scaled840.toList = true := Eq.refl true

private theorem margin840 : marginCheck 12 (adjData adj840) scaled840.toList = true := Eq.refl true

private def vertices840 : Vector code840.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code840.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code840.extra 4))⟩]

private def edges840 : List (code840.Vertex × code840.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code840.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code840.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code840.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code840.extra 4))⟩, Sum.inl 3)]

private theorem increasing840 : MostafaCompact.increasing (vertices840.toList.map (vertexKey code840)) = true := Eq.refl true

private theorem verticesChecked840 : (letI := codeOrder code840; vertexVector code840.Vertex) = vertices840 :=
  vertexVector_of_increasing code840 vertices840 increasing840

private theorem edgesChecked840 : ((orderedEdges code840) == edges840) = true := Eq.refl true

private theorem adjRaw840 : ((predecessorsFrom code840 vertices840 edges840).toList == adj840.toList) = true := Eq.refl true

private theorem adjChecked840 : (letI := codeOrder code840; indexedPredecessors code840.graph) = adj840 := by
  rw [← predecessorsFrom_eq, verticesChecked840, beq_iff_eq.mp edgesChecked840]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw840)

private theorem serial840 : serialCode code840 = [16, 288, 305, 560, 567] := Eq.refl [16, 288, 305, 560, 567]

private theorem decoded840 : decodeKey 4 [16, 288, 305, 560, 567] = some code840 := by
  rw [← serial840]
  exact decodeKey_serial code840 (by decide) (by decide +kernel)

private def code841 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 1, 6].get⟩

private def adj841 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 6], [4, 5, 11], [1, 3], [2, 3], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness841 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled841 : Vector Nat 12 := #v[0, 27, 35, 31, 14, 12, 25, 19, 14, 13, 17, 23]

private theorem bfs841 : bfsCheck 12 (adjData adj841) (witnessData witness841) = true := Eq.refl true

private theorem scores841 : scoresCheck 12 2 (witnessData witness841) scaled841.toList = true := Eq.refl true

private theorem margin841 : marginCheck 12 (adjData adj841) scaled841.toList = true := Eq.refl true

private def vertices841 : Vector code841.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code841.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code841.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code841.extra 4))⟩]

private def edges841 : List (code841.Vertex × code841.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code841.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code841.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code841.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code841.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code841.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code841.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code841.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code841.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code841.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code841.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code841.extra 4))⟩, Sum.inl 3)]

private theorem increasing841 : MostafaCompact.increasing (vertices841.toList.map (vertexKey code841)) = true := Eq.refl true

private theorem verticesChecked841 : (letI := codeOrder code841; vertexVector code841.Vertex) = vertices841 :=
  vertexVector_of_increasing code841 vertices841 increasing841

private theorem edgesChecked841 : ((orderedEdges code841) == edges841) = true := Eq.refl true

private theorem adjRaw841 : ((predecessorsFrom code841 vertices841 edges841).toList == adj841.toList) = true := Eq.refl true

private theorem adjChecked841 : (letI := codeOrder code841; indexedPredecessors code841.graph) = adj841 := by
  rw [← predecessorsFrom_eq, verticesChecked841, beq_iff_eq.mp edgesChecked841]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw841)

private theorem serial841 : serialCode code841 = [16, 288, 305, 561, 566] := Eq.refl [16, 288, 305, 561, 566]

private theorem decoded841 : decodeKey 4 [16, 288, 305, 561, 566] = some code841 := by
  rw [← serial841]
  exact decodeKey_serial code841 (by decide) (by decide +kernel)

private def code842 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 2, 5].get⟩

private def adj842 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 7], [4, 6, 11], [1, 3], [2, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness842 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (1, 1), (4, 2), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled842 : Vector Nat 12 := #v[0, 30, 35, 31, 17, 11, 10, 22, 16, 12, 14, 20]

private theorem bfs842 : bfsCheck 12 (adjData adj842) (witnessData witness842) = true := Eq.refl true

private theorem scores842 : scoresCheck 12 2 (witnessData witness842) scaled842.toList = true := Eq.refl true

private theorem margin842 : marginCheck 12 (adjData adj842) scaled842.toList = true := Eq.refl true

private def vertices842 : Vector code842.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code842.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code842.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code842.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code842.extra 4))⟩]

private def edges842 : List (code842.Vertex × code842.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code842.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code842.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code842.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code842.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code842.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code842.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code842.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code842.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code842.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code842.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code842.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code842.extra 4))⟩, Sum.inl 3)]

private theorem increasing842 : MostafaCompact.increasing (vertices842.toList.map (vertexKey code842)) = true := Eq.refl true

private theorem verticesChecked842 : (letI := codeOrder code842; vertexVector code842.Vertex) = vertices842 :=
  vertexVector_of_increasing code842 vertices842 increasing842

private theorem edgesChecked842 : ((orderedEdges code842) == edges842) = true := Eq.refl true

private theorem adjRaw842 : ((predecessorsFrom code842 vertices842 edges842).toList == adj842.toList) = true := Eq.refl true

private theorem adjChecked842 : (letI := codeOrder code842; indexedPredecessors code842.graph) = adj842 := by
  rw [← predecessorsFrom_eq, verticesChecked842, beq_iff_eq.mp edgesChecked842]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw842)

private theorem serial842 : serialCode code842 = [16, 288, 305, 562, 565] := Eq.refl [16, 288, 305, 562, 565]

private theorem decoded842 : decodeKey 4 [16, 288, 305, 562, 565] = some code842 := by
  rw [← serial842]
  exact decodeKey_serial code842 (by decide) (by decide +kernel)

private def code843 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 1, 3, 4].get⟩

private def adj843 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 5, 8], [4, 7, 11], [1, 3], [2, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [3, 10]]

private def witness843 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(3, 1), (2, 1), (3, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled843 : Vector Nat 12 := #v[0, 31, 36, 32, 18, 14, 10, 12, 18, 12, 11, 16]

private theorem bfs843 : bfsCheck 12 (adjData adj843) (witnessData witness843) = true := Eq.refl true

private theorem scores843 : scoresCheck 12 2 (witnessData witness843) scaled843.toList = true := Eq.refl true

private theorem margin843 : marginCheck 12 (adjData adj843) scaled843.toList = true := Eq.refl true

private def vertices843 : Vector code843.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code843.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code843.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code843.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code843.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code843.extra 4))⟩]

private def edges843 : List (code843.Vertex × code843.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code843.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code843.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code843.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code843.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code843.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code843.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code843.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code843.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code843.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code843.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code843.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code843.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code843.extra 4))⟩, Sum.inl 3)]

private theorem increasing843 : MostafaCompact.increasing (vertices843.toList.map (vertexKey code843)) = true := Eq.refl true

private theorem verticesChecked843 : (letI := codeOrder code843; vertexVector code843.Vertex) = vertices843 :=
  vertexVector_of_increasing code843 vertices843 increasing843

private theorem edgesChecked843 : ((orderedEdges code843) == edges843) = true := Eq.refl true

private theorem adjRaw843 : ((predecessorsFrom code843 vertices843 edges843).toList == adj843.toList) = true := Eq.refl true

private theorem adjChecked843 : (letI := codeOrder code843; indexedPredecessors code843.graph) = adj843 := by
  rw [← predecessorsFrom_eq, verticesChecked843, beq_iff_eq.mp edgesChecked843]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw843)

private theorem serial843 : serialCode code843 = [16, 288, 305, 563, 564] := Eq.refl [16, 288, 305, 563, 564]

private theorem decoded843 : decodeKey 4 [16, 288, 305, 563, 564] = some code843 := by
  rw [← serial843]
  exact decodeKey_serial code843 (by decide) (by decide +kernel)

private def code844 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 0, 6].get⟩

private def adj844 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 6], [2, 5, 11], [1, 5], [3, 4], [2, 7], [6, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness844 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(5, 1), (4, 1), (3, 1), (4, 2), (5, 1), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(6, 2), (5, 2), (4, 2), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled844 : Vector Nat 12 := #v[0, 28, 48, 39, 4, 8, 26, 18, 11, 10, 16, 24]

private theorem bfs844 : bfsCheck 12 (adjData adj844) (witnessData witness844) = true := Eq.refl true

private theorem scores844 : scoresCheck 12 2 (witnessData witness844) scaled844.toList = true := Eq.refl true

private theorem margin844 : marginCheck 12 (adjData adj844) scaled844.toList = true := Eq.refl true

private def vertices844 : Vector code844.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code844.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code844.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code844.extra 4))⟩]

private def edges844 : List (code844.Vertex × code844.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code844.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code844.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code844.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code844.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code844.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code844.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code844.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code844.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code844.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code844.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code844.extra 4))⟩, Sum.inl 3)]

private theorem increasing844 : MostafaCompact.increasing (vertices844.toList.map (vertexKey code844)) = true := Eq.refl true

private theorem verticesChecked844 : (letI := codeOrder code844; vertexVector code844.Vertex) = vertices844 :=
  vertexVector_of_increasing code844 vertices844 increasing844

private theorem edgesChecked844 : ((orderedEdges code844) == edges844) = true := Eq.refl true

private theorem adjRaw844 : ((predecessorsFrom code844 vertices844 edges844).toList == adj844.toList) = true := Eq.refl true

private theorem adjChecked844 : (letI := codeOrder code844; indexedPredecessors code844.graph) = adj844 := by
  rw [← predecessorsFrom_eq, verticesChecked844, beq_iff_eq.mp edgesChecked844]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw844)

private theorem serial844 : serialCode code844 = [16, 288, 306, 560, 566] := Eq.refl [16, 288, 306, 560, 566]

private theorem decoded844 : decodeKey 4 [16, 288, 306, 560, 566] = some code844 := by
  rw [← serial844]
  exact decodeKey_serial code844 (by decide) (by decide +kernel)

private def code845 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 1, 5].get⟩

private def adj845 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 7], [5, 6, 11], [1, 5], [3, 4], [2, 3], [2, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness845 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 3), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 3), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 2), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 2), (1, 1), (1, 1), (0, 1), (2, 1), (4, 2), (5, 3), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (4, 1), (5, 3), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 3), (5, 3), (4, 2), (2, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled845 : Vector Nat 12 := #v[0, 92, 123, 99, 36, 40, 51, 68, 46, 33, 38, 58]

private theorem bfs845 : bfsCheck 12 (adjData adj845) (witnessData witness845) = true := Eq.refl true

private theorem scores845 : scoresCheck 12 6 (witnessData witness845) scaled845.toList = true := Eq.refl true

private theorem margin845 : marginCheck 12 (adjData adj845) scaled845.toList = true := Eq.refl true

private def vertices845 : Vector code845.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code845.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code845.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code845.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code845.extra 4))⟩]

private def edges845 : List (code845.Vertex × code845.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code845.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code845.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code845.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code845.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code845.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code845.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code845.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code845.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code845.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code845.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code845.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code845.extra 4))⟩, Sum.inl 3)]

private theorem increasing845 : MostafaCompact.increasing (vertices845.toList.map (vertexKey code845)) = true := Eq.refl true

private theorem verticesChecked845 : (letI := codeOrder code845; vertexVector code845.Vertex) = vertices845 :=
  vertexVector_of_increasing code845 vertices845 increasing845

private theorem edgesChecked845 : ((orderedEdges code845) == edges845) = true := Eq.refl true

private theorem adjRaw845 : ((predecessorsFrom code845 vertices845 edges845).toList == adj845.toList) = true := Eq.refl true

private theorem adjChecked845 : (letI := codeOrder code845; indexedPredecessors code845.graph) = adj845 := by
  rw [← predecessorsFrom_eq, verticesChecked845, beq_iff_eq.mp edgesChecked845]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw845)

private theorem serial845 : serialCode code845 = [16, 288, 306, 561, 565] := Eq.refl [16, 288, 306, 561, 565]

private theorem decoded845 : decodeKey 4 [16, 288, 306, 561, 565] = some code845 := by
  rw [← serial845]
  exact decodeKey_serial code845 (by decide) (by decide +kernel)

private def code846 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 2, 4].get⟩

private def adj846 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 8], [5, 7, 11], [1, 5], [3, 4], [2, 7], [3, 6], [2, 9], [8, 10], [9, 11], [3, 10]]

private def witness846 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (3, 1), (0, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (4, 2), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled846 : Vector Nat 12 := #v[0, 32, 37, 29, 16, 16, 13, 11, 19, 13, 11, 15]

private theorem bfs846 : bfsCheck 12 (adjData adj846) (witnessData witness846) = true := Eq.refl true

private theorem scores846 : scoresCheck 12 2 (witnessData witness846) scaled846.toList = true := Eq.refl true

private theorem margin846 : marginCheck 12 (adjData adj846) scaled846.toList = true := Eq.refl true

private def vertices846 : Vector code846.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code846.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code846.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code846.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code846.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code846.extra 4))⟩]

private def edges846 : List (code846.Vertex × code846.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code846.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code846.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code846.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code846.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code846.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code846.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code846.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code846.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code846.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code846.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code846.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code846.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code846.extra 4))⟩, Sum.inl 3)]

private theorem increasing846 : MostafaCompact.increasing (vertices846.toList.map (vertexKey code846)) = true := Eq.refl true

private theorem verticesChecked846 : (letI := codeOrder code846; vertexVector code846.Vertex) = vertices846 :=
  vertexVector_of_increasing code846 vertices846 increasing846

private theorem edgesChecked846 : ((orderedEdges code846) == edges846) = true := Eq.refl true

private theorem adjRaw846 : ((predecessorsFrom code846 vertices846 edges846).toList == adj846.toList) = true := Eq.refl true

private theorem adjChecked846 : (letI := codeOrder code846; indexedPredecessors code846.graph) = adj846 := by
  rw [← predecessorsFrom_eq, verticesChecked846, beq_iff_eq.mp edgesChecked846]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw846)

private theorem serial846 : serialCode code846 = [16, 288, 306, 562, 564] := Eq.refl [16, 288, 306, 562, 564]

private theorem decoded846 : decodeKey 4 [16, 288, 306, 562, 564] = some code846 := by
  rw [← serial846]
  exact decodeKey_serial code846 (by decide) (by decide +kernel)

private def code847 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 2, 3, 3].get⟩

private def adj847 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 6, 9], [5, 8, 11], [1, 5], [3, 4], [2, 7], [6, 8], [3, 7], [2, 10], [9, 11], [3, 10]]

private def witness847 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (3, 1), (4, 1), (5, 2)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2)], #v[(2, 1), (1, 1), (0, 1), (4, 3), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 3), (0, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1), (2, 1), (3, 1), (4, 2)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (2, 1), (3, 1), (4, 2), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 2), (4, 2), (3, 1), (1, 1), (3, 1), (2, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled847 : Vector Nat 12 := #v[0, 98, 111, 87, 50, 50, 47, 35, 38, 47, 35, 38]

private theorem bfs847 : bfsCheck 12 (adjData adj847) (witnessData witness847) = true := Eq.refl true

private theorem scores847 : scoresCheck 12 6 (witnessData witness847) scaled847.toList = true := Eq.refl true

private theorem margin847 : marginCheck 12 (adjData adj847) scaled847.toList = true := Eq.refl true

private def vertices847 : Vector code847.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code847.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code847.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code847.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code847.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code847.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code847.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code847.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code847.extra 4))⟩]

private def edges847 : List (code847.Vertex × code847.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code847.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code847.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code847.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code847.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code847.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code847.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code847.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code847.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code847.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code847.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code847.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code847.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code847.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code847.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code847.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code847.extra 4))⟩, Sum.inl 3)]

private theorem increasing847 : MostafaCompact.increasing (vertices847.toList.map (vertexKey code847)) = true := Eq.refl true

private theorem verticesChecked847 : (letI := codeOrder code847; vertexVector code847.Vertex) = vertices847 :=
  vertexVector_of_increasing code847 vertices847 increasing847

private theorem edgesChecked847 : ((orderedEdges code847) == edges847) = true := Eq.refl true

private theorem adjRaw847 : ((predecessorsFrom code847 vertices847 edges847).toList == adj847.toList) = true := Eq.refl true

private theorem adjChecked847 : (letI := codeOrder code847; indexedPredecessors code847.graph) = adj847 := by
  rw [← predecessorsFrom_eq, verticesChecked847, beq_iff_eq.mp edgesChecked847]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw847)

private theorem serial847 : serialCode code847 = [16, 288, 306, 563, 563] := Eq.refl [16, 288, 306, 563, 563]

private theorem decoded847 : decodeKey 4 [16, 288, 306, 563, 563] = some code847 := by
  rw [← serial847]
  exact decodeKey_serial code847 (by decide) (by decide +kernel)

private def code848 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 0, 5].get⟩

private def adj848 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 7], [2, 6, 11], [1, 5], [4, 6], [3, 5], [2, 8], [7, 9], [8, 10], [9, 11], [3, 10]]

private def witness848 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 2), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 2), (4, 2)], #v[(3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (5, 2), (5, 1), (4, 1), (3, 1)], #v[(4, 2), (3, 2), (2, 1), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (5, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled848 : Vector Nat 12 := #v[0, 34, 49, 41, 9, 7, 14, 22, 12, 6, 10, 20]

private theorem bfs848 : bfsCheck 12 (adjData adj848) (witnessData witness848) = true := Eq.refl true

private theorem scores848 : scoresCheck 12 2 (witnessData witness848) scaled848.toList = true := Eq.refl true

private theorem margin848 : marginCheck 12 (adjData adj848) scaled848.toList = true := Eq.refl true

private def vertices848 : Vector code848.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code848.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code848.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code848.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code848.extra 4))⟩]

private def edges848 : List (code848.Vertex × code848.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code848.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code848.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code848.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code848.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code848.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code848.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code848.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code848.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code848.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code848.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code848.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code848.extra 4))⟩, Sum.inl 3)]

private theorem increasing848 : MostafaCompact.increasing (vertices848.toList.map (vertexKey code848)) = true := Eq.refl true

private theorem verticesChecked848 : (letI := codeOrder code848; vertexVector code848.Vertex) = vertices848 :=
  vertexVector_of_increasing code848 vertices848 increasing848

private theorem edgesChecked848 : ((orderedEdges code848) == edges848) = true := Eq.refl true

private theorem adjRaw848 : ((predecessorsFrom code848 vertices848 edges848).toList == adj848.toList) = true := Eq.refl true

private theorem adjChecked848 : (letI := codeOrder code848; indexedPredecessors code848.graph) = adj848 := by
  rw [← predecessorsFrom_eq, verticesChecked848, beq_iff_eq.mp edgesChecked848]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw848)

private theorem serial848 : serialCode code848 = [16, 288, 307, 560, 565] := Eq.refl [16, 288, 307, 560, 565]

private theorem decoded848 : decodeKey 4 [16, 288, 307, 560, 565] = some code848 := by
  rw [← serial848]
  exact decodeKey_serial code848 (by decide) (by decide +kernel)

private def code849 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 1, 4].get⟩

private def adj849 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 7, 8], [6, 7, 11], [1, 5], [4, 6], [3, 5], [2, 3], [2, 9], [8, 10], [9, 11], [3, 10]]

private def witness849 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (3, 1), (1, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled849 : Vector Nat 12 := #v[0, 34, 42, 32, 13, 11, 14, 18, 18, 11, 9, 14]

private theorem bfs849 : bfsCheck 12 (adjData adj849) (witnessData witness849) = true := Eq.refl true

private theorem scores849 : scoresCheck 12 2 (witnessData witness849) scaled849.toList = true := Eq.refl true

private theorem margin849 : marginCheck 12 (adjData adj849) scaled849.toList = true := Eq.refl true

private def vertices849 : Vector code849.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code849.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code849.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code849.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code849.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code849.extra 4))⟩]

private def edges849 : List (code849.Vertex × code849.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code849.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code849.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code849.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code849.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code849.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code849.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code849.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code849.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code849.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code849.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code849.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code849.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code849.extra 4))⟩, Sum.inl 3)]

private theorem increasing849 : MostafaCompact.increasing (vertices849.toList.map (vertexKey code849)) = true := Eq.refl true

private theorem verticesChecked849 : (letI := codeOrder code849; vertexVector code849.Vertex) = vertices849 :=
  vertexVector_of_increasing code849 vertices849 increasing849

private theorem edgesChecked849 : ((orderedEdges code849) == edges849) = true := Eq.refl true

private theorem adjRaw849 : ((predecessorsFrom code849 vertices849 edges849).toList == adj849.toList) = true := Eq.refl true

private theorem adjChecked849 : (letI := codeOrder code849; indexedPredecessors code849.graph) = adj849 := by
  rw [← predecessorsFrom_eq, verticesChecked849, beq_iff_eq.mp edgesChecked849]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw849)

private theorem serial849 : serialCode code849 = [16, 288, 307, 561, 564] := Eq.refl [16, 288, 307, 561, 564]

private theorem decoded849 : decodeKey 4 [16, 288, 307, 561, 564] = some code849 := by
  rw [← serial849]
  exact decodeKey_serial code849 (by decide) (by decide +kernel)

private def code850 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 3, 2, 3].get⟩

private def adj850 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 7, 9], [6, 8, 11], [1, 5], [4, 6], [3, 5], [2, 8], [3, 7], [2, 10], [9, 11], [3, 10]]

private def witness850 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (5, 2), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (4, 2), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1)], #v[(5, 2), (4, 2), (3, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (4, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 1), (4, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (4, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]

private def scaled850 : Vector Nat 12 := #v[0, 35, 38, 27, 16, 14, 16, 14, 12, 16, 12, 12]

private theorem bfs850 : bfsCheck 12 (adjData adj850) (witnessData witness850) = true := Eq.refl true

private theorem scores850 : scoresCheck 12 2 (witnessData witness850) scaled850.toList = true := Eq.refl true

private theorem margin850 : marginCheck 12 (adjData adj850) scaled850.toList = true := Eq.refl true

private def vertices850 : Vector code850.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code850.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code850.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code850.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code850.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code850.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code850.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code850.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code850.extra 4))⟩]

private def edges850 : List (code850.Vertex × code850.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code850.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code850.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code850.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code850.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code850.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code850.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code850.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code850.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code850.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code850.extra 3))⟩, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code850.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code850.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code850.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code850.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code850.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code850.extra 4))⟩, Sum.inl 3)]

private theorem increasing850 : MostafaCompact.increasing (vertices850.toList.map (vertexKey code850)) = true := Eq.refl true

private theorem verticesChecked850 : (letI := codeOrder code850; vertexVector code850.Vertex) = vertices850 :=
  vertexVector_of_increasing code850 vertices850 increasing850

private theorem edgesChecked850 : ((orderedEdges code850) == edges850) = true := Eq.refl true

private theorem adjRaw850 : ((predecessorsFrom code850 vertices850 edges850).toList == adj850.toList) = true := Eq.refl true

private theorem adjChecked850 : (letI := codeOrder code850; indexedPredecessors code850.graph) = adj850 := by
  rw [← predecessorsFrom_eq, verticesChecked850, beq_iff_eq.mp edgesChecked850]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw850)

private theorem serial850 : serialCode code850 = [16, 288, 307, 562, 563] := Eq.refl [16, 288, 307, 562, 563]

private theorem decoded850 : decodeKey 4 [16, 288, 307, 562, 563] = some code850 := by
  rw [← serial850]
  exact decodeKey_serial code850 (by decide) (by decide +kernel)

private def code851 : Code 4 5 := ⟨#v[0, 1, 1, 2, 2].get, #v[1, 2, 3, 3, 3].get, #v[0, 0, 4, 0, 4].get⟩

private def adj851 : Vector (List (Fin 12)) 12 := #v[[1], [0, 2, 4], [1, 3, 8], [2, 7, 11], [1, 5], [4, 6], [5, 7], [3, 6], [2, 9], [8, 10], [9, 11], [3, 10]]

private def witness851 : Vector (Vector (ℕ × ℕ) 12) 12 := #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (5, 2), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]

private def scaled851 : Vector Nat 12 := #v[0, 38, 48, 41, 14, 8, 10, 18, 17, 7, 6, 15]

private theorem bfs851 : bfsCheck 12 (adjData adj851) (witnessData witness851) = true := Eq.refl true

private theorem scores851 : scoresCheck 12 2 (witnessData witness851) scaled851.toList = true := Eq.refl true

private theorem margin851 : marginCheck 12 (adjData adj851) scaled851.toList = true := Eq.refl true

private def vertices851 : Vector code851.Vertex 12 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code851.extra 4))⟩]

private def edges851 : List (code851.Vertex × code851.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code851.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code851.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code851.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code851.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code851.extra 2))⟩, Sum.inl 3), (Sum.inl 2, Sum.inl 3), (Sum.inl 2, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code851.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code851.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code851.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code851.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code851.extra 4))⟩, Sum.inl 3)]

private theorem increasing851 : MostafaCompact.increasing (vertices851.toList.map (vertexKey code851)) = true := Eq.refl true

private theorem verticesChecked851 : (letI := codeOrder code851; vertexVector code851.Vertex) = vertices851 :=
  vertexVector_of_increasing code851 vertices851 increasing851

private theorem edgesChecked851 : ((orderedEdges code851) == edges851) = true := Eq.refl true

private theorem adjRaw851 : ((predecessorsFrom code851 vertices851 edges851).toList == adj851.toList) = true := Eq.refl true

private theorem adjChecked851 : (letI := codeOrder code851; indexedPredecessors code851.graph) = adj851 := by
  rw [← predecessorsFrom_eq, verticesChecked851, beq_iff_eq.mp edgesChecked851]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw851)

private theorem serial851 : serialCode code851 = [16, 288, 308, 560, 564] := Eq.refl [16, 288, 308, 560, 564]

private theorem decoded851 : decodeKey 4 [16, 288, 308, 560, 564] = some code851 := by
  rw [← serial851]
  exact decodeKey_serial code851 (by decide) (by decide +kernel)

private theorem orderedKeys : (MostafaK4Gap.exportedKeys4.drop 840).take 12 = [[16, 288, 305, 560, 567], [16, 288, 305, 561, 566], [16, 288, 305, 562, 565], [16, 288, 305, 563, 564], [16, 288, 306, 560, 566], [16, 288, 306, 561, 565], [16, 288, 306, 562, 564], [16, 288, 306, 563, 563], [16, 288, 307, 560, 565], [16, 288, 307, 561, 564], [16, 288, 307, 562, 563], [16, 288, 308, 560, 564]] :=
  Eq.refl [[16, 288, 305, 560, 567], [16, 288, 305, 561, 566], [16, 288, 305, 562, 565], [16, 288, 305, 563, 564], [16, 288, 306, 560, 566], [16, 288, 306, 561, 565], [16, 288, 306, 562, 564], [16, 288, 306, 563, 563], [16, 288, 307, 560, 565], [16, 288, 307, 561, 564], [16, 288, 307, 562, 563], [16, 288, 308, 560, 564]]

theorem slice840 : ScoresOnRange 4 MostafaK4Gap.exportedKeys4 840 12 := by
  unfold ScoresOnRange
  rw [orderedKeys]
  exact (scoresOn_cons decoded840 (MostafaFinal.strict_of_compact code840 adj840 witness840
    scaled840 2 adjChecked840.symm bfs840 scores840 margin840)
  (scoresOn_cons decoded841 (MostafaFinal.strict_of_compact code841 adj841 witness841
    scaled841 2 adjChecked841.symm bfs841 scores841 margin841)
  (scoresOn_cons decoded842 (MostafaFinal.strict_of_compact code842 adj842 witness842
    scaled842 2 adjChecked842.symm bfs842 scores842 margin842)
  (scoresOn_cons decoded843 (MostafaFinal.strict_of_compact code843 adj843 witness843
    scaled843 2 adjChecked843.symm bfs843 scores843 margin843)
  (scoresOn_cons decoded844 (MostafaFinal.strict_of_compact code844 adj844 witness844
    scaled844 2 adjChecked844.symm bfs844 scores844 margin844)
  (scoresOn_cons decoded845 (MostafaFinal.strict_of_compact code845 adj845 witness845
    scaled845 6 adjChecked845.symm bfs845 scores845 margin845)
  (scoresOn_cons decoded846 (MostafaFinal.strict_of_compact code846 adj846 witness846
    scaled846 2 adjChecked846.symm bfs846 scores846 margin846)
  (scoresOn_cons decoded847 (MostafaFinal.strict_of_compact code847 adj847 witness847
    scaled847 6 adjChecked847.symm bfs847 scores847 margin847)
  (scoresOn_cons decoded848 (MostafaFinal.strict_of_compact code848 adj848 witness848
    scaled848 2 adjChecked848.symm bfs848 scores848 margin848)
  (scoresOn_cons decoded849 (MostafaFinal.strict_of_compact code849 adj849 witness849
    scaled849 2 adjChecked849.symm bfs849 scores849 margin849)
  (scoresOn_cons decoded850 (MostafaFinal.strict_of_compact code850 adj850 witness850
    scaled850 2 adjChecked850.symm bfs850 scores850 margin850)
  (scoresOn_cons decoded851 (MostafaFinal.strict_of_compact code851 adj851 witness851
    scaled851 2 adjChecked851.symm bfs851 scores851 margin851)
  (scoresOn_nil 4)))))))))))))

end Orbit4At840N12Extra
