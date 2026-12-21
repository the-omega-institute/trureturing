/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through300/ScoreK4From0090To0095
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

namespace ScoreK4From0090To0095

private def code90 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 0, 5].get⟩
private def adj90 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 6], [4, 7, 11], [2, 4], [5, 8], [7, 9], [8, 10], [9, 11], [5, 10]]
private def witness90 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (3, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled90 : Vector Nat 12 := #v[0, 20, 48, 36, 60, 64, 0, 22, 10, 4, 10, 22]
private def vertices90 : Vector code90.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code90.extra 4))⟩]
private def edges90 : List (code90.Vertex × code90.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code90.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code90.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code90.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code90.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code90.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw90 : bfsCheck 12 (adjData adj90) (witnessData witness90) = true :=
  Eq.refl true
private theorem scoresRaw90 : scoresCheck 12 2 (witnessData witness90) scaled90.toList = true :=
  Eq.refl true
private theorem marginRaw90 : marginCheck 12 (adjData adj90) scaled90.toList = true :=
  Eq.refl true
private theorem increasingRaw90 : increasing (vertices90.toList.map (vertexKey code90)) = true :=
  Eq.refl true
private theorem edgesRaw90 : ((orderedEdges code90) == edges90) = true :=
  Eq.refl true
private theorem adjRaw90 :
    ((predecessorsFrom code90 vertices90 edges90).toList == adj90.toList) = true :=
  Eq.refl true

private theorem adjChecked90 :
    (letI := codeOrder code90; indexedPredecessors code90.graph) = adj90 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code90 vertices90 increasingRaw90,
    beq_iff_eq.mp edgesRaw90]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw90)

private theorem strict90 :
    4 * codeD code90 < (Fintype.card code90.Vertex - 6) * codeC code90 :=
  MostafaFinal.strict_of_compact code90 adj90 witness90 scaled90 2
    adjChecked90.symm bfsRaw90 scoresRaw90 marginRaw90

private theorem decoded90 : decodeKey 4 [18, 288, 289, 560, 821] = some code90 := by
  have hserial : serialCode code90 = [18, 288, 289, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code90 (by decide) (by decide +kernel)

private def code91 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 1, 4].get⟩
private def adj91 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 6, 7], [7, 8, 11], [2, 4], [4, 5], [5, 9], [8, 10], [9, 11], [5, 10]]
private def witness91 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (4, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled91 : Vector Nat 12 := #v[0, 10, 24, 18, 30, 29, 0, 30, 8, 1, 1, 8]
private def vertices91 : Vector code91.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code91.extra 4))⟩]
private def edges91 : List (code91.Vertex × code91.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code91.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code91.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code91.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code91.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code91.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code91.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw91 : bfsCheck 12 (adjData adj91) (witnessData witness91) = true :=
  Eq.refl true
private theorem scoresRaw91 : scoresCheck 12 1 (witnessData witness91) scaled91.toList = true :=
  Eq.refl true
private theorem marginRaw91 : marginCheck 12 (adjData adj91) scaled91.toList = true :=
  Eq.refl true
private theorem increasingRaw91 : increasing (vertices91.toList.map (vertexKey code91)) = true :=
  Eq.refl true
private theorem edgesRaw91 : ((orderedEdges code91) == edges91) = true :=
  Eq.refl true
private theorem adjRaw91 :
    ((predecessorsFrom code91 vertices91 edges91).toList == adj91.toList) = true :=
  Eq.refl true

private theorem adjChecked91 :
    (letI := codeOrder code91; indexedPredecessors code91.graph) = adj91 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code91 vertices91 increasingRaw91,
    beq_iff_eq.mp edgesRaw91]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw91)

private theorem strict91 :
    4 * codeD code91 < (Fintype.card code91.Vertex - 6) * codeC code91 :=
  MostafaFinal.strict_of_compact code91 adj91 witness91 scaled91 1
    adjChecked91.symm bfsRaw91 scoresRaw91 marginRaw91

private theorem decoded91 : decodeKey 4 [18, 288, 289, 561, 820] = some code91 := by
  have hserial : serialCode code91 = [18, 288, 289, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code91 (by decide) (by decide +kernel)

private def code92 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 1, 2, 3].get⟩
private def adj92 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 6, 7], [8, 9, 11], [2, 4], [4, 8], [5, 7], [5, 10], [9, 11], [5, 10]]
private def witness92 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (7, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (5, 2), (2, 2), (6, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled92 : Vector Nat 12 := #v[0, 20, 48, 36, 60, 49, 0, 60, 56, 9, 1, 9]
private def vertices92 : Vector code92.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code92.extra 4))⟩]
private def edges92 : List (code92.Vertex × code92.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code92.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code92.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code92.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code92.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code92.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code92.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code92.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw92 : bfsCheck 12 (adjData adj92) (witnessData witness92) = true :=
  Eq.refl true
private theorem scoresRaw92 : scoresCheck 12 2 (witnessData witness92) scaled92.toList = true :=
  Eq.refl true
private theorem marginRaw92 : marginCheck 12 (adjData adj92) scaled92.toList = true :=
  Eq.refl true
private theorem increasingRaw92 : increasing (vertices92.toList.map (vertexKey code92)) = true :=
  Eq.refl true
private theorem edgesRaw92 : ((orderedEdges code92) == edges92) = true :=
  Eq.refl true
private theorem adjRaw92 :
    ((predecessorsFrom code92 vertices92 edges92).toList == adj92.toList) = true :=
  Eq.refl true

private theorem adjChecked92 :
    (letI := codeOrder code92; indexedPredecessors code92.graph) = adj92 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code92 vertices92 increasingRaw92,
    beq_iff_eq.mp edgesRaw92]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw92)

private theorem strict92 :
    4 * codeD code92 < (Fintype.card code92.Vertex - 6) * codeC code92 :=
  MostafaFinal.strict_of_compact code92 adj92 witness92 scaled92 2
    adjChecked92.symm bfsRaw92 scoresRaw92 marginRaw92

private theorem decoded92 : decodeKey 4 [18, 288, 289, 562, 819] = some code92 := by
  have hserial : serialCode code92 = [18, 288, 289, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code92 (by decide) (by decide +kernel)

private def code93 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 0, 4].get⟩
private def adj93 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 5, 7], [4, 8, 11], [2, 7], [4, 6], [5, 9], [8, 10], [9, 11], [5, 10]]
private def witness93 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (5, 1), (4, 1), (5, 2), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (4, 1), (3, 1), (4, 2), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (1, 1), (2, 2), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (0, 1), (3, 2), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (3, 2), (0, 1), (1, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (1, 1), (4, 2), (3, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled93 : Vector Nat 12 := #v[0, 20, 54, 36, 64, 58, 4, 6, 16, 2, 2, 16]
private def vertices93 : Vector code93.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code93.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code93.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code93.extra 4))⟩]
private def edges93 : List (code93.Vertex × code93.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code93.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code93.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code93.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code93.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code93.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code93.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code93.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code93.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw93 : bfsCheck 12 (adjData adj93) (witnessData witness93) = true :=
  Eq.refl true
private theorem scoresRaw93 : scoresCheck 12 2 (witnessData witness93) scaled93.toList = true :=
  Eq.refl true
private theorem marginRaw93 : marginCheck 12 (adjData adj93) scaled93.toList = true :=
  Eq.refl true
private theorem increasingRaw93 : increasing (vertices93.toList.map (vertexKey code93)) = true :=
  Eq.refl true
private theorem edgesRaw93 : ((orderedEdges code93) == edges93) = true :=
  Eq.refl true
private theorem adjRaw93 :
    ((predecessorsFrom code93 vertices93 edges93).toList == adj93.toList) = true :=
  Eq.refl true

private theorem adjChecked93 :
    (letI := codeOrder code93; indexedPredecessors code93.graph) = adj93 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code93 vertices93 increasingRaw93,
    beq_iff_eq.mp edgesRaw93]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw93)

private theorem strict93 :
    4 * codeD code93 < (Fintype.card code93.Vertex - 6) * codeC code93 :=
  MostafaFinal.strict_of_compact code93 adj93 witness93 scaled93 2
    adjChecked93.symm bfsRaw93 scoresRaw93 marginRaw93

private theorem decoded93 : decodeKey 4 [18, 288, 290, 560, 820] = some code93 := by
  have hserial : serialCode code93 = [18, 288, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code93 (by decide) (by decide +kernel)

private def code94 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[2, 0, 2, 1, 3].get⟩
private def adj94 : Vector (List (Fin 12)) 12 := #v[[1], [0, 3], [3, 4, 6], [1, 2], [2, 7, 8], [8, 9, 11], [2, 7], [4, 6], [4, 5], [5, 10], [9, 11], [5, 10]]
private def witness94 : Vector (Vector (Nat × Nat) 12) 12 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (6, 1), (4, 1), (5, 2), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 4), (5, 2)], #v[(5, 2), (4, 2), (2, 2), (3, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(8, 2), (7, 2), (5, 2), (6, 2), (4, 2), (2, 2), (6, 4), (5, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled94 : Vector Nat 12 := #v[0, 40, 108, 72, 128, 98, 8, 12, 112, 18, 2, 18]
private def vertices94 : Vector code94.Vertex 12 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code94.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code94.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code94.extra 4))⟩]
private def edges94 : List (code94.Vertex × code94.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code94.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code94.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code94.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code94.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code94.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code94.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code94.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code94.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code94.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code94.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw94 : bfsCheck 12 (adjData adj94) (witnessData witness94) = true :=
  Eq.refl true
private theorem scoresRaw94 : scoresCheck 12 4 (witnessData witness94) scaled94.toList = true :=
  Eq.refl true
private theorem marginRaw94 : marginCheck 12 (adjData adj94) scaled94.toList = true :=
  Eq.refl true
private theorem increasingRaw94 : increasing (vertices94.toList.map (vertexKey code94)) = true :=
  Eq.refl true
private theorem edgesRaw94 : ((orderedEdges code94) == edges94) = true :=
  Eq.refl true
private theorem adjRaw94 :
    ((predecessorsFrom code94 vertices94 edges94).toList == adj94.toList) = true :=
  Eq.refl true

private theorem adjChecked94 :
    (letI := codeOrder code94; indexedPredecessors code94.graph) = adj94 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code94 vertices94 increasingRaw94,
    beq_iff_eq.mp edgesRaw94]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw94)

private theorem strict94 :
    4 * codeD code94 < (Fintype.card code94.Vertex - 6) * codeC code94 :=
  MostafaFinal.strict_of_compact code94 adj94 witness94 scaled94 4
    adjChecked94.symm bfsRaw94 scoresRaw94 marginRaw94

private theorem decoded94 : decodeKey 4 [18, 288, 290, 561, 819] = some code94 := by
  have hserial : serialCode code94 = [18, 288, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code94 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [18, 288, 289, 560, 821],
  [18, 288, 289, 561, 820],
  [18, 288, 289, 562, 819],
  [18, 288, 290, 560, 820],
  [18, 288, 290, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code90, code91, code92, code93, code94] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded90, decoded91, decoded92, decoded93, decoded94]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict90
  · exact strict91
  · exact strict92
  · exact strict93
  · exact strict94

end ScoreK4From0090To0095
