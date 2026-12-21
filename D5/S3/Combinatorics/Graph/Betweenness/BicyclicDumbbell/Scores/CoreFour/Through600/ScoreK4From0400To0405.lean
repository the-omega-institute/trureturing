/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0400To0405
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

namespace ScoreK4From0400To0405

private def code400 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 1, 7].get⟩
private def adj400 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [7, 8, 14], [2, 6], [3, 5], [3, 4], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness400 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 2), (4, 1), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 2), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 2), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (4, 2), (0, 1), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2), (5, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 2), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 2), (8, 2), (7, 2), (6, 2), (4, 2), (8, 4), (7, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (3, 1), (7, 2), (6, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled400 : Vector Nat 15 := #v[0, 52, 116, 186, 214, 6, 20, 192, 88, 60, 32, 18, 32, 60, 88]
private def vertices400 : Vector code400.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code400.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code400.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code400.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code400.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code400.extra 4))⟩]
private def edges400 : List (code400.Vertex × code400.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code400.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code400.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code400.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code400.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code400.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code400.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code400.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code400.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code400.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code400.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code400.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code400.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code400.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code400.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code400.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code400.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw400 : bfsCheck 15 (adjData adj400) (witnessData witness400) = true :=
  Eq.refl true
private theorem scoresRaw400 : scoresCheck 15 4 (witnessData witness400) scaled400.toList = true :=
  Eq.refl true
private theorem marginRaw400 : marginCheck 15 (adjData adj400) scaled400.toList = true :=
  Eq.refl true
private theorem increasingRaw400 : increasing (vertices400.toList.map (vertexKey code400)) = true :=
  Eq.refl true
private theorem edgesRaw400 : ((orderedEdges code400) == edges400) = true :=
  Eq.refl true
private theorem adjRaw400 :
    ((predecessorsFrom code400 vertices400 edges400).toList == adj400.toList) = true :=
  Eq.refl true

private theorem adjChecked400 :
    (letI := codeOrder code400; indexedPredecessors code400.graph) = adj400 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code400 vertices400 increasingRaw400,
    beq_iff_eq.mp edgesRaw400]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw400)

private theorem strict400 :
    4 * codeD code400 < (Fintype.card code400.Vertex - 6) * codeC code400 :=
  MostafaFinal.strict_of_compact code400 adj400 witness400 scaled400 4
    adjChecked400.symm bfsRaw400 scoresRaw400 marginRaw400

private theorem decoded400 : decodeKey 4 [17, 288, 290, 561, 823] = some code400 := by
  have hserial : serialCode code400 = [17, 288, 290, 561, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code400 (by decide) (by decide +kernel)

private def code401 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 2, 6].get⟩
private def adj401 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [8, 9, 14], [2, 6], [3, 5], [3, 8], [4, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness401 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 2), (4, 1), (5, 1), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 2), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 2), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (5, 2), (0, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 2), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (3, 1), (8, 2), (7, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (3, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 2), (6, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled401 : Vector Nat 15 := #v[0, 26, 58, 93, 102, 3, 10, 96, 98, 38, 22, 6, 6, 22, 38]
private def vertices401 : Vector code401.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code401.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code401.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code401.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code401.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code401.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code401.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code401.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code401.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code401.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code401.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code401.extra 4))⟩]
private def edges401 : List (code401.Vertex × code401.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code401.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code401.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code401.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code401.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code401.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code401.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code401.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code401.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code401.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code401.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code401.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code401.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code401.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code401.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code401.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code401.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code401.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code401.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code401.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code401.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code401.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code401.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw401 : bfsCheck 15 (adjData adj401) (witnessData witness401) = true :=
  Eq.refl true
private theorem scoresRaw401 : scoresCheck 15 2 (witnessData witness401) scaled401.toList = true :=
  Eq.refl true
private theorem marginRaw401 : marginCheck 15 (adjData adj401) scaled401.toList = true :=
  Eq.refl true
private theorem increasingRaw401 : increasing (vertices401.toList.map (vertexKey code401)) = true :=
  Eq.refl true
private theorem edgesRaw401 : ((orderedEdges code401) == edges401) = true :=
  Eq.refl true
private theorem adjRaw401 :
    ((predecessorsFrom code401 vertices401 edges401).toList == adj401.toList) = true :=
  Eq.refl true

private theorem adjChecked401 :
    (letI := codeOrder code401; indexedPredecessors code401.graph) = adj401 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code401 vertices401 increasingRaw401,
    beq_iff_eq.mp edgesRaw401]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw401)

private theorem strict401 :
    4 * codeD code401 < (Fintype.card code401.Vertex - 6) * codeC code401 :=
  MostafaFinal.strict_of_compact code401 adj401 witness401 scaled401 2
    adjChecked401.symm bfsRaw401 scoresRaw401 marginRaw401

private theorem decoded401 : decodeKey 4 [17, 288, 290, 562, 822] = some code401 := by
  have hserial : serialCode code401 = [17, 288, 290, 562, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code401 (by decide) (by decide +kernel)

private def code402 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 3, 5].get⟩
private def adj402 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [9, 10, 14], [2, 6], [3, 5], [3, 8], [7, 9], [4, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness402 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (7, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (0, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (6, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 2), (9, 2), (8, 2), (7, 2), (3, 2), (9, 4), (8, 2), (6, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (2, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled402 : Vector Nat 15 := #v[0, 52, 116, 186, 188, 6, 20, 192, 196, 192, 62, 26, 8, 26, 62]
private def vertices402 : Vector code402.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code402.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code402.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code402.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code402.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code402.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code402.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code402.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code402.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code402.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code402.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code402.extra 4))⟩]
private def edges402 : List (code402.Vertex × code402.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code402.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code402.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code402.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code402.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code402.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code402.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code402.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code402.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code402.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code402.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code402.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code402.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code402.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code402.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code402.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code402.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code402.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code402.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code402.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code402.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code402.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code402.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw402 : bfsCheck 15 (adjData adj402) (witnessData witness402) = true :=
  Eq.refl true
private theorem scoresRaw402 : scoresCheck 15 4 (witnessData witness402) scaled402.toList = true :=
  Eq.refl true
private theorem marginRaw402 : marginCheck 15 (adjData adj402) scaled402.toList = true :=
  Eq.refl true
private theorem increasingRaw402 : increasing (vertices402.toList.map (vertexKey code402)) = true :=
  Eq.refl true
private theorem edgesRaw402 : ((orderedEdges code402) == edges402) = true :=
  Eq.refl true
private theorem adjRaw402 :
    ((predecessorsFrom code402 vertices402 edges402).toList == adj402.toList) = true :=
  Eq.refl true

private theorem adjChecked402 :
    (letI := codeOrder code402; indexedPredecessors code402.graph) = adj402 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code402 vertices402 increasingRaw402,
    beq_iff_eq.mp edgesRaw402]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw402)

private theorem strict402 :
    4 * codeD code402 < (Fintype.card code402.Vertex - 6) * codeC code402 :=
  MostafaFinal.strict_of_compact code402 adj402 witness402 scaled402 4
    adjChecked402.symm bfsRaw402 scoresRaw402 marginRaw402

private theorem decoded402 : decodeKey 4 [17, 288, 290, 563, 821] = some code402 := by
  have hserial : serialCode code402 = [17, 288, 290, 563, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code402 (by decide) (by decide +kernel)

private def code403 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 4, 4].get⟩
private def adj403 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [10, 11, 14], [2, 6], [3, 5], [3, 8], [7, 9], [8, 10], [4, 9], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness403 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (8, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 1), (10, 1), (9, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (7, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (6, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (5, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (0, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (7, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (6, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 1), (9, 1), (8, 1), (7, 1), (2, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (8, 1), (7, 1), (2, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (1, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled403 : Vector Nat 15 := #v[0, 26, 58, 93, 82, 3, 10, 96, 98, 96, 90, 22, 2, 2, 22]
private def vertices403 : Vector code403.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code403.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code403.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code403.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code403.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code403.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code403.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code403.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code403.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code403.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code403.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code403.extra 4))⟩]
private def edges403 : List (code403.Vertex × code403.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code403.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code403.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code403.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code403.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code403.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code403.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code403.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code403.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code403.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code403.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code403.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code403.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code403.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code403.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code403.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code403.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code403.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code403.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code403.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code403.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code403.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code403.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw403 : bfsCheck 15 (adjData adj403) (witnessData witness403) = true :=
  Eq.refl true
private theorem scoresRaw403 : scoresCheck 15 2 (witnessData witness403) scaled403.toList = true :=
  Eq.refl true
private theorem marginRaw403 : marginCheck 15 (adjData adj403) scaled403.toList = true :=
  Eq.refl true
private theorem increasingRaw403 : increasing (vertices403.toList.map (vertexKey code403)) = true :=
  Eq.refl true
private theorem edgesRaw403 : ((orderedEdges code403) == edges403) = true :=
  Eq.refl true
private theorem adjRaw403 :
    ((predecessorsFrom code403 vertices403 edges403).toList == adj403.toList) = true :=
  Eq.refl true

private theorem adjChecked403 :
    (letI := codeOrder code403; indexedPredecessors code403.graph) = adj403 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code403 vertices403 increasingRaw403,
    beq_iff_eq.mp edgesRaw403]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw403)

private theorem strict403 :
    4 * codeD code403 < (Fintype.card code403.Vertex - 6) * codeC code403 :=
  MostafaFinal.strict_of_compact code403 adj403 witness403 scaled403 2
    adjChecked403.symm bfsRaw403 scoresRaw403 marginRaw403

private theorem decoded403 : decodeKey 4 [17, 288, 290, 564, 820] = some code403 := by
  have hserial : serialCode code403 = [17, 288, 290, 564, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code403 (by decide) (by decide +kernel)

private def code404 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 2, 5, 3].get⟩
private def adj404 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 6, 7], [11, 12, 14], [2, 6], [3, 5], [3, 8], [7, 9], [8, 10], [9, 11], [4, 10], [4, 13], [12, 14], [4, 13]]
private def witness404 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (9, 1), (3, 1), (4, 2), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (10, 1), (11, 2), (10, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (8, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (7, 1), (1, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (6, 1), (2, 2), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(9, 1), (8, 1), (7, 1), (6, 1), (0, 1), (8, 2), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 2), (8, 2), (0, 1), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(4, 2), (3, 2), (2, 2), (1, 1), (7, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 2), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (4, 1), (4, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (3, 1), (5, 2), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 2), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 2), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 1), (9, 1), (8, 1), (7, 1), (1, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 2), (10, 2), (9, 2), (8, 2), (2, 2), (10, 4), (9, 2), (7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 1), (9, 1), (8, 1), (7, 1), (1, 1), (9, 2), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled404 : Vector Nat 15 := #v[0, 52, 116, 186, 134, 6, 20, 192, 196, 192, 180, 160, 24, 2, 24]
private def vertices404 : Vector code404.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code404.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code404.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code404.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code404.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code404.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code404.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code404.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code404.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code404.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code404.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code404.extra 4))⟩]
private def edges404 : List (code404.Vertex × code404.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code404.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code404.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code404.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code404.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code404.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code404.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code404.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code404.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code404.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code404.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code404.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code404.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code404.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code404.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code404.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code404.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code404.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code404.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code404.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code404.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code404.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code404.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw404 : bfsCheck 15 (adjData adj404) (witnessData witness404) = true :=
  Eq.refl true
private theorem scoresRaw404 : scoresCheck 15 4 (witnessData witness404) scaled404.toList = true :=
  Eq.refl true
private theorem marginRaw404 : marginCheck 15 (adjData adj404) scaled404.toList = true :=
  Eq.refl true
private theorem increasingRaw404 : increasing (vertices404.toList.map (vertexKey code404)) = true :=
  Eq.refl true
private theorem edgesRaw404 : ((orderedEdges code404) == edges404) = true :=
  Eq.refl true
private theorem adjRaw404 :
    ((predecessorsFrom code404 vertices404 edges404).toList == adj404.toList) = true :=
  Eq.refl true

private theorem adjChecked404 :
    (letI := codeOrder code404; indexedPredecessors code404.graph) = adj404 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code404 vertices404 increasingRaw404,
    beq_iff_eq.mp edgesRaw404]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw404)

private theorem strict404 :
    4 * codeD code404 < (Fintype.card code404.Vertex - 6) * codeC code404 :=
  MostafaFinal.strict_of_compact code404 adj404 witness404 scaled404 4
    adjChecked404.symm bfsRaw404 scoresRaw404 marginRaw404

private theorem decoded404 : decodeKey 4 [17, 288, 290, 565, 819] = some code404 := by
  have hserial : serialCode code404 = [17, 288, 290, 565, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code404 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 290, 561, 823],
  [17, 288, 290, 562, 822],
  [17, 288, 290, 563, 821],
  [17, 288, 290, 564, 820],
  [17, 288, 290, 565, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code400, code401, code402, code403, code404] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded400, decoded401, decoded402, decoded403, decoded404]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict400
  · exact strict401
  · exact strict402
  · exact strict403
  · exact strict404

end ScoreK4From0400To0405
