/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0355To0360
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

namespace ScoreK4From0355To0360

private def code355 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 6, 3].get⟩
private def adj355 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [11, 13, 14], [1, 2], [2, 7], [6, 8], [7, 9], [8, 10], [9, 14], [4, 12], [11, 13], [4, 12], [4, 10]]
private def witness355 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (10, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (11, 2), (12, 4), (11, 2), (9, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (9, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (10, 2), (11, 4), (10, 2), (8, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (7, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (8, 1), (9, 2), (8, 1), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (8, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (9, 1), (10, 2), (9, 1), (7, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (0, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 2), (1, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (8, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (9, 1), (10, 2), (9, 1), (7, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (6, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (7, 1), (8, 2), (7, 1), (5, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (7, 2), (6, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (4, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 2), (5, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (3, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 2), (4, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (1, 1)], #v[(11, 2), (10, 2), (8, 1), (9, 1), (1, 1), (9, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 2), (2, 1)], #v[(12, 4), (11, 4), (9, 2), (10, 2), (2, 2), (10, 2), (8, 2), (7, 2), (6, 2), (5, 2), (4, 2), (1, 1), (0, 1), (1, 1), (3, 2)], #v[(11, 2), (10, 2), (8, 1), (9, 1), (1, 1), (9, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 2), (1, 1), (0, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (0, 1)]]
private def scaled355 : Vector Nat 15 := #v[0, 54, 162, 44, 134, 44, 180, 192, 196, 192, 180, 24, 2, 24, 160]
private def vertices355 : Vector code355.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code355.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code355.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code355.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code355.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code355.extra 4))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code355.extra 3))⟩]
private def edges355 : List (code355.Vertex × code355.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code355.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code355.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code355.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code355.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code355.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code355.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code355.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code355.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code355.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code355.extra 3))⟩), (Sum.inr ⟨3, (⟨5, by decide⟩ : Fin (code355.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code355.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code355.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code355.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code355.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code355.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code355.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw355 : bfsCheck 15 (adjData adj355) (witnessData witness355) = true :=
  Eq.refl true
private theorem scoresRaw355 : scoresCheck 15 4 (witnessData witness355) scaled355.toList = true :=
  Eq.refl true
private theorem marginRaw355 : marginCheck 15 (adjData adj355) scaled355.toList = true :=
  Eq.refl true
private theorem increasingRaw355 : increasing (vertices355.toList.map (vertexKey code355)) = true :=
  Eq.refl true
private theorem edgesRaw355 : ((orderedEdges code355) == edges355) = true :=
  Eq.refl true
private theorem adjRaw355 :
    ((predecessorsFrom code355 vertices355 edges355).toList == adj355.toList) = true :=
  Eq.refl true

private theorem adjChecked355 :
    (letI := codeOrder code355; indexedPredecessors code355.graph) = adj355 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code355 vertices355 increasingRaw355,
    beq_iff_eq.mp edgesRaw355]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw355)

private theorem strict355 :
    4 * codeD code355 < (Fintype.card code355.Vertex - 6) * codeC code355 :=
  MostafaFinal.strict_of_compact code355 adj355 witness355 scaled355 4
    adjChecked355.symm bfsRaw355 scoresRaw355 marginRaw355

private theorem decoded355 : decodeKey 4 [16, 289, 289, 566, 819] = some code355 := by
  have hserial : serialCode code355 = [16, 289, 289, 566, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code355 (by decide) (by decide +kernel)

private def code356 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 0, 8].get⟩
private def adj356 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 4, 6], [1, 2], [2, 7, 14], [1, 6], [2, 5], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness356 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (3, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (0, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (3, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (7, 1), (6, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (4, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (3, 1), (6, 1), (5, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (2, 1), (5, 1), (4, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled356 : Vector Nat 15 := #v[0, 14, 46, 20, 54, 2, 10, 24, 18, 12, 6, 6, 12, 18, 24]
private def vertices356 : Vector code356.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code356.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code356.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code356.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code356.extra 4))⟩]
private def edges356 : List (code356.Vertex × code356.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code356.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code356.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code356.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code356.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code356.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code356.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code356.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code356.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code356.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code356.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code356.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code356.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code356.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code356.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code356.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw356 : bfsCheck 15 (adjData adj356) (witnessData witness356) = true :=
  Eq.refl true
private theorem scoresRaw356 : scoresCheck 15 1 (witnessData witness356) scaled356.toList = true :=
  Eq.refl true
private theorem marginRaw356 : marginCheck 15 (adjData adj356) scaled356.toList = true :=
  Eq.refl true
private theorem increasingRaw356 : increasing (vertices356.toList.map (vertexKey code356)) = true :=
  Eq.refl true
private theorem edgesRaw356 : ((orderedEdges code356) == edges356) = true :=
  Eq.refl true
private theorem adjRaw356 :
    ((predecessorsFrom code356 vertices356 edges356).toList == adj356.toList) = true :=
  Eq.refl true

private theorem adjChecked356 :
    (letI := codeOrder code356; indexedPredecessors code356.graph) = adj356 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code356 vertices356 increasingRaw356,
    beq_iff_eq.mp edgesRaw356]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw356)

private theorem strict356 :
    4 * codeD code356 < (Fintype.card code356.Vertex - 6) * codeC code356 :=
  MostafaFinal.strict_of_compact code356 adj356 witness356 scaled356 1
    adjChecked356.symm bfsRaw356 scoresRaw356 marginRaw356

private theorem decoded356 : decodeKey 4 [16, 289, 290, 560, 824] = some code356 := by
  have hserial : serialCode code356 = [16, 289, 290, 560, 824] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code356 (by decide) (by decide +kernel)

private def code357 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 1, 7].get⟩
private def adj357 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [7, 8, 14], [1, 6], [2, 5], [2, 4], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness357 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (0, 1), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (4, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (1, 1), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(9, 2), (8, 2), (6, 2), (7, 2), (4, 2), (8, 2), (7, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (3, 1), (7, 1), (6, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (2, 1), (6, 1), (5, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled357 : Vector Nat 15 := #v[0, 28, 92, 40, 107, 4, 20, 96, 44, 30, 16, 9, 16, 30, 44]
private def vertices357 : Vector code357.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code357.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code357.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code357.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code357.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code357.extra 4))⟩]
private def edges357 : List (code357.Vertex × code357.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code357.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code357.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code357.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code357.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code357.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code357.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code357.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code357.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code357.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code357.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code357.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code357.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code357.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code357.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code357.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code357.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw357 : bfsCheck 15 (adjData adj357) (witnessData witness357) = true :=
  Eq.refl true
private theorem scoresRaw357 : scoresCheck 15 2 (witnessData witness357) scaled357.toList = true :=
  Eq.refl true
private theorem marginRaw357 : marginCheck 15 (adjData adj357) scaled357.toList = true :=
  Eq.refl true
private theorem increasingRaw357 : increasing (vertices357.toList.map (vertexKey code357)) = true :=
  Eq.refl true
private theorem edgesRaw357 : ((orderedEdges code357) == edges357) = true :=
  Eq.refl true
private theorem adjRaw357 :
    ((predecessorsFrom code357 vertices357 edges357).toList == adj357.toList) = true :=
  Eq.refl true

private theorem adjChecked357 :
    (letI := codeOrder code357; indexedPredecessors code357.graph) = adj357 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code357 vertices357 increasingRaw357,
    beq_iff_eq.mp edgesRaw357]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw357)

private theorem strict357 :
    4 * codeD code357 < (Fintype.card code357.Vertex - 6) * codeC code357 :=
  MostafaFinal.strict_of_compact code357 adj357 witness357 scaled357 2
    adjChecked357.symm bfsRaw357 scoresRaw357 marginRaw357

private theorem decoded357 : decodeKey 4 [16, 289, 290, 561, 823] = some code357 := by
  have hserial : serialCode code357 = [16, 289, 290, 561, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code357 (by decide) (by decide +kernel)

private def code358 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 2, 6].get⟩
private def adj358 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [8, 9, 14], [1, 6], [2, 5], [2, 8], [4, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness358 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 1), (9, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (0, 1), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (5, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (1, 1), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (3, 1), (8, 1), (7, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (3, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (2, 1), (7, 1), (6, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (1, 1), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled358 : Vector Nat 15 := #v[0, 14, 46, 20, 51, 2, 10, 48, 49, 19, 11, 3, 3, 11, 19]
private def vertices358 : Vector code358.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code358.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code358.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code358.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code358.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code358.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code358.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code358.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code358.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code358.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code358.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code358.extra 4))⟩]
private def edges358 : List (code358.Vertex × code358.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code358.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code358.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code358.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code358.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code358.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code358.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code358.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code358.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code358.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code358.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code358.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code358.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code358.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code358.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code358.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code358.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code358.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code358.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code358.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code358.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code358.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code358.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw358 : bfsCheck 15 (adjData adj358) (witnessData witness358) = true :=
  Eq.refl true
private theorem scoresRaw358 : scoresCheck 15 1 (witnessData witness358) scaled358.toList = true :=
  Eq.refl true
private theorem marginRaw358 : marginCheck 15 (adjData adj358) scaled358.toList = true :=
  Eq.refl true
private theorem increasingRaw358 : increasing (vertices358.toList.map (vertexKey code358)) = true :=
  Eq.refl true
private theorem edgesRaw358 : ((orderedEdges code358) == edges358) = true :=
  Eq.refl true
private theorem adjRaw358 :
    ((predecessorsFrom code358 vertices358 edges358).toList == adj358.toList) = true :=
  Eq.refl true

private theorem adjChecked358 :
    (letI := codeOrder code358; indexedPredecessors code358.graph) = adj358 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code358 vertices358 increasingRaw358,
    beq_iff_eq.mp edgesRaw358]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw358)

private theorem strict358 :
    4 * codeD code358 < (Fintype.card code358.Vertex - 6) * codeC code358 :=
  MostafaFinal.strict_of_compact code358 adj358 witness358 scaled358 1
    adjChecked358.symm bfsRaw358 scoresRaw358 marginRaw358

private theorem decoded358 : decodeKey 4 [16, 289, 290, 562, 822] = some code358 := by
  have hserial : serialCode code358 = [16, 289, 290, 562, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code358 (by decide) (by decide +kernel)

private def code359 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 2, 3, 5].get⟩
private def adj359 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 6, 7], [1, 2], [9, 10, 14], [1, 6], [2, 5], [2, 8], [7, 9], [4, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness359 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 1), (2, 1), (7, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (10, 2), (9, 1), (8, 1)], #v[(1, 1), (0, 1), (2, 1), (1, 1), (6, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (0, 1), (1, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (4, 1), (5, 1), (0, 1), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (2, 1), (2, 1), (6, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(5, 1), (4, 1), (2, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (3, 1), (4, 1), (1, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (2, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(10, 2), (9, 2), (7, 2), (8, 2), (3, 2), (9, 2), (8, 2), (6, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 1), (8, 1), (6, 1), (7, 1), (2, 1), (8, 1), (7, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (5, 1), (6, 1), (1, 1), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled359 : Vector Nat 15 := #v[0, 28, 92, 40, 94, 4, 20, 96, 98, 96, 31, 13, 4, 13, 31]
private def vertices359 : Vector code359.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code359.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code359.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code359.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code359.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code359.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code359.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code359.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code359.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code359.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code359.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code359.extra 4))⟩]
private def edges359 : List (code359.Vertex × code359.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code359.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code359.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code359.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code359.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code359.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code359.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code359.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code359.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code359.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code359.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code359.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code359.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code359.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code359.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code359.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code359.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code359.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code359.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code359.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code359.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code359.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code359.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw359 : bfsCheck 15 (adjData adj359) (witnessData witness359) = true :=
  Eq.refl true
private theorem scoresRaw359 : scoresCheck 15 2 (witnessData witness359) scaled359.toList = true :=
  Eq.refl true
private theorem marginRaw359 : marginCheck 15 (adjData adj359) scaled359.toList = true :=
  Eq.refl true
private theorem increasingRaw359 : increasing (vertices359.toList.map (vertexKey code359)) = true :=
  Eq.refl true
private theorem edgesRaw359 : ((orderedEdges code359) == edges359) = true :=
  Eq.refl true
private theorem adjRaw359 :
    ((predecessorsFrom code359 vertices359 edges359).toList == adj359.toList) = true :=
  Eq.refl true

private theorem adjChecked359 :
    (letI := codeOrder code359; indexedPredecessors code359.graph) = adj359 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code359 vertices359 increasingRaw359,
    beq_iff_eq.mp edgesRaw359]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw359)

private theorem strict359 :
    4 * codeD code359 < (Fintype.card code359.Vertex - 6) * codeC code359 :=
  MostafaFinal.strict_of_compact code359 adj359 witness359 scaled359 2
    adjChecked359.symm bfsRaw359 scoresRaw359 marginRaw359

private theorem decoded359 : decodeKey 4 [16, 289, 290, 563, 821] = some code359 := by
  have hserial : serialCode code359 = [16, 289, 290, 563, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code359 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 289, 566, 819],
  [16, 289, 290, 560, 824],
  [16, 289, 290, 561, 823],
  [16, 289, 290, 562, 822],
  [16, 289, 290, 563, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code355, code356, code357, code358, code359] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded355, decoded356, decoded357, decoded358, decoded359]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict355
  · exact strict356
  · exact strict357
  · exact strict358
  · exact strict359

end ScoreK4From0355To0360
