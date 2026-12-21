/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0135To0140
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/FourCorePrefix
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Certify strict native score inequalities for five four-core representatives. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.CompactAdjacency
import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Scoring.NormalizedMargin

open MostafaLeaf MostafaSubdivision MostafaSparseGeodesics
open MostafaIndexedAdjacency MostafaCompact
set_option maxRecDepth 40000
set_option maxHeartbeats 0

namespace ScoreK4From0135To0140

private def code135 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 1, 4].get⟩
private def adj135 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [8, 9, 12], [2, 3], [1, 7], [2, 6], [2, 4], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness135 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (6, 2), (3, 1), (2, 1), (3, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (5, 2), (2, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (0, 1), (3, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (3, 2), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (2, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (1, 1), (4, 1), (5, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled135 : Vector Nat 13 := #v[0, 26, 76, 19, 66, 29, 19, 29, 70, 18, 2, 2, 18]
private def vertices135 : Vector code135.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code135.extra 4))⟩]
private def edges135 : List (code135.Vertex × code135.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code135.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code135.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code135.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code135.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code135.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code135.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code135.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code135.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code135.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code135.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw135 : bfsCheck 13 (adjData adj135) (witnessData witness135) = true :=
  Eq.refl true
private theorem scoresRaw135 : scoresCheck 13 2 (witnessData witness135) scaled135.toList = true :=
  Eq.refl true
private theorem marginRaw135 : marginCheck 13 (adjData adj135) scaled135.toList = true :=
  Eq.refl true
private theorem increasingRaw135 : increasing (vertices135.toList.map (vertexKey code135)) = true :=
  Eq.refl true
private theorem edgesRaw135 : ((orderedEdges code135) == edges135) = true :=
  Eq.refl true
private theorem adjRaw135 :
    ((predecessorsFrom code135 vertices135 edges135).toList == adj135.toList) = true :=
  Eq.refl true

private theorem adjChecked135 :
    (letI := codeOrder code135; indexedPredecessors code135.graph) = adj135 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code135 vertices135 increasingRaw135,
    beq_iff_eq.mp edgesRaw135]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw135)

private theorem strict135 :
    4 * codeD code135 < (Fintype.card code135.Vertex - 6) * codeC code135 :=
  MostafaFinal.strict_of_compact code135 adj135 witness135 scaled135 2
    adjChecked135.symm bfsRaw135 scoresRaw135 marginRaw135

private theorem decoded135 : decodeKey 4 [16, 290, 290, 561, 820] = some code135 := by
  have hserial : serialCode code135 = [16, 290, 290, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code135 (by decide) (by decide +kernel)

private def code136 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 2, 2, 3].get⟩
private def adj136 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 7, 8], [1, 5], [9, 10, 12], [2, 3], [1, 7], [2, 6], [2, 9], [4, 8], [4, 11], [10, 12], [4, 11]]
private def witness136 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 2), (2, 1), (7, 2), (3, 1), (2, 1), (3, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(1, 1), (0, 1), (3, 2), (1, 1), (6, 2), (2, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(4, 2), (3, 2), (0, 1), (2, 1), (3, 1), (1, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (5, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 2), (6, 2), (3, 1), (5, 1), (0, 1), (4, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (4, 1), (0, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (3, 2), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (3, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 2), (5, 2), (2, 1), (4, 1), (1, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 4), (8, 4), (5, 2), (7, 2), (2, 2), (6, 2), (7, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (4, 1), (6, 1), (1, 1), (5, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled136 : Vector Nat 13 := #v[0, 52, 152, 38, 110, 58, 38, 58, 140, 128, 20, 2, 20]
private def vertices136 : Vector code136.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code136.extra 4))⟩]
private def edges136 : List (code136.Vertex × code136.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code136.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code136.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code136.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code136.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code136.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code136.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code136.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code136.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code136.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw136 : bfsCheck 13 (adjData adj136) (witnessData witness136) = true :=
  Eq.refl true
private theorem scoresRaw136 : scoresCheck 13 4 (witnessData witness136) scaled136.toList = true :=
  Eq.refl true
private theorem marginRaw136 : marginCheck 13 (adjData adj136) scaled136.toList = true :=
  Eq.refl true
private theorem increasingRaw136 : increasing (vertices136.toList.map (vertexKey code136)) = true :=
  Eq.refl true
private theorem edgesRaw136 : ((orderedEdges code136) == edges136) = true :=
  Eq.refl true
private theorem adjRaw136 :
    ((predecessorsFrom code136 vertices136 edges136).toList == adj136.toList) = true :=
  Eq.refl true

private theorem adjChecked136 :
    (letI := codeOrder code136; indexedPredecessors code136.graph) = adj136 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code136 vertices136 increasingRaw136,
    beq_iff_eq.mp edgesRaw136]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw136)

private theorem strict136 :
    4 * codeD code136 < (Fintype.card code136.Vertex - 6) * codeC code136 :=
  MostafaFinal.strict_of_compact code136 adj136 witness136 scaled136 4
    adjChecked136.symm bfsRaw136 scoresRaw136 marginRaw136

private theorem decoded136 : decodeKey 4 [16, 290, 290, 562, 819] = some code136 := by
  have hserial : serialCode code136 = [16, 290, 290, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code136 (by decide) (by decide +kernel)

private def code137 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 0, 4].get⟩
private def adj137 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [4, 5, 8], [1, 5], [2, 9, 12], [2, 3], [1, 7], [6, 8], [2, 7], [4, 10], [9, 11], [10, 12], [4, 11]]
private def witness137 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (2, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled137 : Vector Nat 13 := #v[0, 14, 38, 15, 33, 19, 5, 9, 13, 9, 1, 1, 9]
private def vertices137 : Vector code137.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code137.extra 4))⟩]
private def edges137 : List (code137.Vertex × code137.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code137.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code137.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code137.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code137.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code137.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code137.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code137.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code137.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code137.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw137 : bfsCheck 13 (adjData adj137) (witnessData witness137) = true :=
  Eq.refl true
private theorem scoresRaw137 : scoresCheck 13 1 (witnessData witness137) scaled137.toList = true :=
  Eq.refl true
private theorem marginRaw137 : marginCheck 13 (adjData adj137) scaled137.toList = true :=
  Eq.refl true
private theorem increasingRaw137 : increasing (vertices137.toList.map (vertexKey code137)) = true :=
  Eq.refl true
private theorem edgesRaw137 : ((orderedEdges code137) == edges137) = true :=
  Eq.refl true
private theorem adjRaw137 :
    ((predecessorsFrom code137 vertices137 edges137).toList == adj137.toList) = true :=
  Eq.refl true

private theorem adjChecked137 :
    (letI := codeOrder code137; indexedPredecessors code137.graph) = adj137 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code137 vertices137 increasingRaw137,
    beq_iff_eq.mp edgesRaw137]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw137)

private theorem strict137 :
    4 * codeD code137 < (Fintype.card code137.Vertex - 6) * codeC code137 :=
  MostafaFinal.strict_of_compact code137 adj137 witness137 scaled137 1
    adjChecked137.symm bfsRaw137 scoresRaw137 marginRaw137

private theorem decoded137 : decodeKey 4 [16, 290, 291, 560, 820] = some code137 := by
  have hserial : serialCode code137 = [16, 290, 291, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code137 (by decide) (by decide +kernel)

private def code138 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 3, 1, 3].get⟩
private def adj138 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [5, 8, 9], [1, 5], [9, 10, 12], [2, 3], [1, 7], [6, 8], [2, 7], [2, 4], [4, 11], [10, 12], [4, 11]]
private def witness138 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (6, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (5, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (3, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (0, 1), (3, 1), (5, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (2, 1), (5, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (3, 1), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (4, 2), (6, 2), (2, 2), (5, 2), (7, 2), (6, 2), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (3, 1), (5, 1), (1, 1), (4, 1), (6, 1), (5, 1), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled138 : Vector Nat 13 := #v[0, 28, 76, 30, 55, 38, 10, 18, 26, 64, 10, 1, 10]
private def vertices138 : Vector code138.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code138.extra 4))⟩]
private def edges138 : List (code138.Vertex × code138.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code138.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code138.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code138.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code138.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code138.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code138.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code138.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code138.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code138.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code138.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw138 : bfsCheck 13 (adjData adj138) (witnessData witness138) = true :=
  Eq.refl true
private theorem scoresRaw138 : scoresCheck 13 2 (witnessData witness138) scaled138.toList = true :=
  Eq.refl true
private theorem marginRaw138 : marginCheck 13 (adjData adj138) scaled138.toList = true :=
  Eq.refl true
private theorem increasingRaw138 : increasing (vertices138.toList.map (vertexKey code138)) = true :=
  Eq.refl true
private theorem edgesRaw138 : ((orderedEdges code138) == edges138) = true :=
  Eq.refl true
private theorem adjRaw138 :
    ((predecessorsFrom code138 vertices138 edges138).toList == adj138.toList) = true :=
  Eq.refl true

private theorem adjChecked138 :
    (letI := codeOrder code138; indexedPredecessors code138.graph) = adj138 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code138 vertices138 increasingRaw138,
    beq_iff_eq.mp edgesRaw138]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw138)

private theorem strict138 :
    4 * codeD code138 < (Fintype.card code138.Vertex - 6) * codeC code138 :=
  MostafaFinal.strict_of_compact code138 adj138 witness138 scaled138 2
    adjChecked138.symm bfsRaw138 scoresRaw138 marginRaw138

private theorem decoded138 : decodeKey 4 [16, 290, 291, 561, 819] = some code138 := by
  have hserial : serialCode code138 = [16, 290, 291, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code138 (by decide) (by decide +kernel)

private def code139 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 2, 4, 0, 3].get⟩
private def adj139 : Vector (List (Fin 13)) 13 := #v[[1], [0, 3, 6], [4, 5, 9], [1, 5], [2, 10, 12], [2, 3], [1, 7], [6, 8], [7, 9], [2, 8], [4, 11], [10, 12], [4, 11]]
private def witness139 : Vector (Vector (Nat × Nat) 13) 13 :=
  #v[#v[(0, 1), (1, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (6, 1), (7, 2), (6, 1)], #v[(1, 1), (0, 1), (3, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (0, 1), (2, 1), (1, 1), (1, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (0, 1), (2, 1), (5, 2), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 2), (2, 1), (5, 2), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 2), (7, 4), (6, 2)], #v[(3, 1), (2, 1), (3, 1), (3, 1), (4, 1), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (4, 2), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 2), (4, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2)], #v[(7, 2), (6, 2), (3, 2), (5, 2), (2, 2), (4, 2), (7, 4), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (2, 1), (4, 1), (1, 1), (3, 1), (6, 2), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled139 : Vector Nat 13 := #v[0, 70, 148, 68, 110, 80, 28, 32, 44, 58, 20, 2, 20]
private def vertices139 : Vector code139.Vertex 13 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code139.extra 4))⟩]
private def edges139 : List (code139.Vertex × code139.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code139.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code139.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code139.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code139.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code139.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code139.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code139.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw139 : bfsCheck 13 (adjData adj139) (witnessData witness139) = true :=
  Eq.refl true
private theorem scoresRaw139 : scoresCheck 13 4 (witnessData witness139) scaled139.toList = true :=
  Eq.refl true
private theorem marginRaw139 : marginCheck 13 (adjData adj139) scaled139.toList = true :=
  Eq.refl true
private theorem increasingRaw139 : increasing (vertices139.toList.map (vertexKey code139)) = true :=
  Eq.refl true
private theorem edgesRaw139 : ((orderedEdges code139) == edges139) = true :=
  Eq.refl true
private theorem adjRaw139 :
    ((predecessorsFrom code139 vertices139 edges139).toList == adj139.toList) = true :=
  Eq.refl true

private theorem adjChecked139 :
    (letI := codeOrder code139; indexedPredecessors code139.graph) = adj139 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code139 vertices139 increasingRaw139,
    beq_iff_eq.mp edgesRaw139]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw139)

private theorem strict139 :
    4 * codeD code139 < (Fintype.card code139.Vertex - 6) * codeC code139 :=
  MostafaFinal.strict_of_compact code139 adj139 witness139 scaled139 4
    adjChecked139.symm bfsRaw139 scoresRaw139 marginRaw139

private theorem decoded139 : decodeKey 4 [16, 290, 292, 560, 819] = some code139 := by
  have hserial : serialCode code139 = [16, 290, 292, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code139 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 290, 290, 561, 820],
  [16, 290, 290, 562, 819],
  [16, 290, 291, 560, 820],
  [16, 290, 291, 561, 819],
  [16, 290, 292, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code135, code136, code137, code138, code139] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded135, decoded136, decoded137, decoded138, decoded139]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict135
  · exact strict136
  · exact strict137
  · exact strict138
  · exact strict139

end ScoreK4From0135To0140
