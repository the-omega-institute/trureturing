/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0350To0355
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

namespace ScoreK4From0350To0355

private def code350 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 1, 8].get⟩
private def adj350 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [6, 7, 14], [1, 2], [2, 4], [4, 8], [7, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness350 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (5, 2), (2, 1), (4, 2), (6, 2), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2), (6, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (4, 2), (1, 1), (3, 2), (5, 2), (6, 2), (7, 2), (8, 2), (8, 2), (7, 2), (6, 2), (5, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (3, 1), (2, 2), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (0, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (3, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (1, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (4, 1), (7, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (4, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (3, 1), (6, 1), (4, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled350 : Vector Nat 15 := #v[0, 27, 81, 22, 108, 22, 90, 48, 36, 24, 12, 12, 24, 36, 48]
private def vertices350 : Vector code350.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code350.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code350.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code350.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code350.extra 4))⟩]
private def edges350 : List (code350.Vertex × code350.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code350.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code350.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code350.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code350.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code350.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code350.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code350.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code350.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code350.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code350.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code350.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code350.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code350.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code350.extra 4))⟩), (Sum.inr ⟨4, (⟨7, by decide⟩ : Fin (code350.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw350 : bfsCheck 15 (adjData adj350) (witnessData witness350) = true :=
  Eq.refl true
private theorem scoresRaw350 : scoresCheck 15 2 (witnessData witness350) scaled350.toList = true :=
  Eq.refl true
private theorem marginRaw350 : marginCheck 15 (adjData adj350) scaled350.toList = true :=
  Eq.refl true
private theorem increasingRaw350 : increasing (vertices350.toList.map (vertexKey code350)) = true :=
  Eq.refl true
private theorem edgesRaw350 : ((orderedEdges code350) == edges350) = true :=
  Eq.refl true
private theorem adjRaw350 :
    ((predecessorsFrom code350 vertices350 edges350).toList == adj350.toList) = true :=
  Eq.refl true

private theorem adjChecked350 :
    (letI := codeOrder code350; indexedPredecessors code350.graph) = adj350 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code350 vertices350 increasingRaw350,
    beq_iff_eq.mp edgesRaw350]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw350)

private theorem strict350 :
    4 * codeD code350 < (Fintype.card code350.Vertex - 6) * codeC code350 :=
  MostafaFinal.strict_of_compact code350 adj350 witness350 scaled350 2
    adjChecked350.symm bfsRaw350 scoresRaw350 marginRaw350

private theorem decoded350 : decodeKey 4 [16, 289, 289, 561, 824] = some code350 := by
  have hserial : serialCode code350 = [16, 289, 289, 561, 824] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code350 (by decide) (by decide +kernel)

private def code351 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 2, 7].get⟩
private def adj351 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [7, 8, 14], [1, 2], [2, 7], [4, 6], [4, 9], [8, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness351 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (6, 2), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2), (7, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (5, 2), (1, 1), (3, 2), (4, 2), (6, 2), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2), (6, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (3, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (4, 1), (2, 2), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (0, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (4, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1), (5, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (2, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (1, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (3, 1), (7, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 2)], #v[(10, 4), (9, 4), (7, 2), (8, 2), (4, 2), (8, 2), (6, 2), (5, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (3, 1), (7, 1), (5, 1), (4, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (2, 1), (6, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled351 : Vector Nat 15 := #v[0, 54, 162, 44, 214, 44, 180, 192, 88, 60, 32, 18, 32, 60, 88]
private def vertices351 : Vector code351.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code351.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code351.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code351.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code351.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code351.extra 4))⟩]
private def edges351 : List (code351.Vertex × code351.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code351.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code351.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code351.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code351.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code351.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code351.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code351.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code351.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code351.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code351.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code351.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code351.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code351.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code351.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code351.extra 4))⟩), (Sum.inr ⟨4, (⟨6, by decide⟩ : Fin (code351.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw351 : bfsCheck 15 (adjData adj351) (witnessData witness351) = true :=
  Eq.refl true
private theorem scoresRaw351 : scoresCheck 15 4 (witnessData witness351) scaled351.toList = true :=
  Eq.refl true
private theorem marginRaw351 : marginCheck 15 (adjData adj351) scaled351.toList = true :=
  Eq.refl true
private theorem increasingRaw351 : increasing (vertices351.toList.map (vertexKey code351)) = true :=
  Eq.refl true
private theorem edgesRaw351 : ((orderedEdges code351) == edges351) = true :=
  Eq.refl true
private theorem adjRaw351 :
    ((predecessorsFrom code351 vertices351 edges351).toList == adj351.toList) = true :=
  Eq.refl true

private theorem adjChecked351 :
    (letI := codeOrder code351; indexedPredecessors code351.graph) = adj351 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code351 vertices351 increasingRaw351,
    beq_iff_eq.mp edgesRaw351]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw351)

private theorem strict351 :
    4 * codeD code351 < (Fintype.card code351.Vertex - 6) * codeC code351 :=
  MostafaFinal.strict_of_compact code351 adj351 witness351 scaled351 4
    adjChecked351.symm bfsRaw351 scoresRaw351 marginRaw351

private theorem decoded351 : decodeKey 4 [16, 289, 289, 562, 823] = some code351 := by
  have hserial : serialCode code351 = [16, 289, 289, 562, 823] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code351 (by decide) (by decide +kernel)

private def code352 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 3, 6].get⟩
private def adj352 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [8, 9, 14], [1, 2], [2, 7], [6, 8], [4, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness352 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (7, 2), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (10, 2), (10, 2), (9, 2), (8, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (6, 2), (1, 1), (3, 2), (4, 2), (5, 2), (7, 2), (8, 2), (9, 2), (9, 2), (8, 2), (7, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (4, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (5, 1), (2, 2), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (0, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (5, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 1), (8, 1), (7, 1), (6, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (2, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (1, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (3, 1), (8, 1), (6, 1), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (3, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (2, 1), (7, 1), (5, 1), (4, 1), (3, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled352 : Vector Nat 15 := #v[0, 27, 81, 22, 102, 22, 90, 96, 98, 38, 22, 6, 6, 22, 38]
private def vertices352 : Vector code352.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code352.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code352.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code352.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code352.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code352.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code352.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code352.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code352.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code352.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code352.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code352.extra 4))⟩]
private def edges352 : List (code352.Vertex × code352.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code352.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code352.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code352.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code352.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code352.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code352.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code352.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code352.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code352.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code352.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code352.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code352.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code352.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code352.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code352.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code352.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code352.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code352.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code352.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code352.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code352.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code352.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw352 : bfsCheck 15 (adjData adj352) (witnessData witness352) = true :=
  Eq.refl true
private theorem scoresRaw352 : scoresCheck 15 2 (witnessData witness352) scaled352.toList = true :=
  Eq.refl true
private theorem marginRaw352 : marginCheck 15 (adjData adj352) scaled352.toList = true :=
  Eq.refl true
private theorem increasingRaw352 : increasing (vertices352.toList.map (vertexKey code352)) = true :=
  Eq.refl true
private theorem edgesRaw352 : ((orderedEdges code352) == edges352) = true :=
  Eq.refl true
private theorem adjRaw352 :
    ((predecessorsFrom code352 vertices352 edges352).toList == adj352.toList) = true :=
  Eq.refl true

private theorem adjChecked352 :
    (letI := codeOrder code352; indexedPredecessors code352.graph) = adj352 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code352 vertices352 increasingRaw352,
    beq_iff_eq.mp edgesRaw352]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw352)

private theorem strict352 :
    4 * codeD code352 < (Fintype.card code352.Vertex - 6) * codeC code352 :=
  MostafaFinal.strict_of_compact code352 adj352 witness352 scaled352 2
    adjChecked352.symm bfsRaw352 scoresRaw352 marginRaw352

private theorem decoded352 : decodeKey 4 [16, 289, 289, 563, 822] = some code352 := by
  have hserial : serialCode code352 = [16, 289, 289, 563, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code352 (by decide) (by decide +kernel)

private def code353 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 4, 5].get⟩
private def adj353 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [9, 10, 14], [1, 2], [2, 7], [6, 8], [7, 9], [4, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness353 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (8, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (11, 4), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (7, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (5, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (6, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (0, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (6, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (9, 2), (8, 1), (7, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (3, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (1, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (2, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(11, 4), (10, 4), (8, 2), (9, 2), (3, 2), (9, 2), (7, 2), (6, 2), (5, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (2, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (1, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled353 : Vector Nat 15 := #v[0, 54, 162, 44, 188, 44, 180, 192, 196, 192, 62, 26, 8, 26, 62]
private def vertices353 : Vector code353.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code353.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code353.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code353.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code353.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code353.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code353.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code353.extra 4))⟩]
private def edges353 : List (code353.Vertex × code353.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code353.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code353.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code353.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code353.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code353.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code353.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code353.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code353.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code353.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code353.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code353.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code353.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code353.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code353.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code353.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code353.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code353.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code353.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code353.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw353 : bfsCheck 15 (adjData adj353) (witnessData witness353) = true :=
  Eq.refl true
private theorem scoresRaw353 : scoresCheck 15 4 (witnessData witness353) scaled353.toList = true :=
  Eq.refl true
private theorem marginRaw353 : marginCheck 15 (adjData adj353) scaled353.toList = true :=
  Eq.refl true
private theorem increasingRaw353 : increasing (vertices353.toList.map (vertexKey code353)) = true :=
  Eq.refl true
private theorem edgesRaw353 : ((orderedEdges code353) == edges353) = true :=
  Eq.refl true
private theorem adjRaw353 :
    ((predecessorsFrom code353 vertices353 edges353).toList == adj353.toList) = true :=
  Eq.refl true

private theorem adjChecked353 :
    (letI := codeOrder code353; indexedPredecessors code353.graph) = adj353 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code353 vertices353 increasingRaw353,
    beq_iff_eq.mp edgesRaw353]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw353)

private theorem strict353 :
    4 * codeD code353 < (Fintype.card code353.Vertex - 6) * codeC code353 :=
  MostafaFinal.strict_of_compact code353 adj353 witness353 scaled353 4
    adjChecked353.symm bfsRaw353 scoresRaw353 marginRaw353

private theorem decoded353 : decodeKey 4 [16, 289, 289, 564, 821] = some code353 := by
  have hserial : serialCode code353 = [16, 289, 289, 564, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code353 (by decide) (by decide +kernel)

private def code354 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[0, 1, 1, 5, 4].get⟩
private def adj354 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3, 5], [3, 5, 6], [1, 2], [10, 11, 14], [1, 2], [2, 7], [6, 8], [7, 9], [8, 10], [4, 9], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness354 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (3, 2), (2, 1), (9, 2), (2, 1), (4, 2), (5, 2), (6, 2), (7, 2), (8, 2), (10, 2), (11, 2), (11, 2), (10, 2)], #v[(1, 1), (0, 1), (2, 2), (1, 1), (8, 2), (1, 1), (3, 2), (4, 2), (5, 2), (6, 2), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(3, 2), (2, 2), (0, 1), (1, 1), (6, 1), (1, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(2, 1), (1, 1), (1, 1), (0, 1), (7, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(9, 2), (8, 2), (6, 1), (7, 1), (0, 1), (7, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(2, 1), (1, 1), (1, 1), (2, 2), (7, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(4, 2), (3, 2), (1, 1), (2, 1), (5, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(5, 2), (4, 2), (2, 1), (3, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(6, 2), (5, 2), (3, 1), (4, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 2), (6, 2), (4, 1), (5, 1), (2, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (5, 1), (6, 1), (1, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (1, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(11, 2), (10, 2), (8, 1), (9, 1), (2, 1), (9, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(11, 2), (10, 2), (8, 1), (9, 1), (2, 1), (9, 1), (7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (7, 1), (8, 1), (1, 1), (8, 1), (6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled354 : Vector Nat 15 := #v[0, 27, 81, 22, 82, 22, 90, 96, 98, 96, 90, 22, 2, 2, 22]
private def vertices354 : Vector code354.Vertex 15 := #v[Sum.inl 0, Sum.inl 1, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code354.extra 1))⟩, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code354.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code354.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code354.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code354.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code354.extra 4))⟩]
private def edges354 : List (code354.Vertex × code354.Vertex) := [(Sum.inl 0, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code354.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code354.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code354.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code354.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code354.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code354.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code354.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code354.extra 3))⟩), (Sum.inr ⟨3, (⟨3, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code354.extra 3))⟩), (Sum.inr ⟨3, (⟨4, by decide⟩ : Fin (code354.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code354.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code354.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code354.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code354.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code354.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code354.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code354.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code354.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw354 : bfsCheck 15 (adjData adj354) (witnessData witness354) = true :=
  Eq.refl true
private theorem scoresRaw354 : scoresCheck 15 2 (witnessData witness354) scaled354.toList = true :=
  Eq.refl true
private theorem marginRaw354 : marginCheck 15 (adjData adj354) scaled354.toList = true :=
  Eq.refl true
private theorem increasingRaw354 : increasing (vertices354.toList.map (vertexKey code354)) = true :=
  Eq.refl true
private theorem edgesRaw354 : ((orderedEdges code354) == edges354) = true :=
  Eq.refl true
private theorem adjRaw354 :
    ((predecessorsFrom code354 vertices354 edges354).toList == adj354.toList) = true :=
  Eq.refl true

private theorem adjChecked354 :
    (letI := codeOrder code354; indexedPredecessors code354.graph) = adj354 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code354 vertices354 increasingRaw354,
    beq_iff_eq.mp edgesRaw354]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw354)

private theorem strict354 :
    4 * codeD code354 < (Fintype.card code354.Vertex - 6) * codeC code354 :=
  MostafaFinal.strict_of_compact code354 adj354 witness354 scaled354 2
    adjChecked354.symm bfsRaw354 scoresRaw354 marginRaw354

private theorem decoded354 : decodeKey 4 [16, 289, 289, 565, 820] = some code354 := by
  have hserial : serialCode code354 = [16, 289, 289, 565, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code354 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [16, 289, 289, 561, 824],
  [16, 289, 289, 562, 823],
  [16, 289, 289, 563, 822],
  [16, 289, 289, 564, 821],
  [16, 289, 289, 565, 820]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code350, code351, code352, code353, code354] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded350, decoded351, decoded352, decoded353, decoded354]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict350
  · exact strict351
  · exact strict352
  · exact strict353
  · exact strict354

end ScoreK4From0350To0355
