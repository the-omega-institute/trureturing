/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0410To0415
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

namespace ScoreK4From0410To0415

private def code410 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 0, 6].get⟩
private def adj410 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 8], [3, 9, 14], [2, 6], [5, 7], [6, 8], [3, 7], [4, 10], [9, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness410 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1), (5, 1), (6, 1), (7, 1), (7, 1), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 2), (3, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 2), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (4, 2), (1, 1), (0, 1), (1, 1), (2, 1), (5, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (3, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 2), (5, 1), (4, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled410 : Vector Nat 15 := #v[0, 26, 73, 108, 102, 17, 6, 11, 27, 38, 22, 6, 6, 22, 38]
private def vertices410 : Vector code410.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code410.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code410.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code410.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code410.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code410.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code410.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code410.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code410.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code410.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code410.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code410.extra 4))⟩]
private def edges410 : List (code410.Vertex × code410.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code410.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code410.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code410.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code410.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code410.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code410.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code410.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code410.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code410.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code410.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code410.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code410.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code410.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code410.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code410.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code410.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code410.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code410.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code410.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code410.extra 4))⟩, Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code410.extra 4))⟩), (Sum.inr ⟨4, (⟨5, by decide⟩ : Fin (code410.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw410 : bfsCheck 15 (adjData adj410) (witnessData witness410) = true :=
  Eq.refl true
private theorem scoresRaw410 : scoresCheck 15 2 (witnessData witness410) scaled410.toList = true :=
  Eq.refl true
private theorem marginRaw410 : marginCheck 15 (adjData adj410) scaled410.toList = true :=
  Eq.refl true
private theorem increasingRaw410 : increasing (vertices410.toList.map (vertexKey code410)) = true :=
  Eq.refl true
private theorem edgesRaw410 : ((orderedEdges code410) == edges410) = true :=
  Eq.refl true
private theorem adjRaw410 :
    ((predecessorsFrom code410 vertices410 edges410).toList == adj410.toList) = true :=
  Eq.refl true

private theorem adjChecked410 :
    (letI := codeOrder code410; indexedPredecessors code410.graph) = adj410 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code410 vertices410 increasingRaw410,
    beq_iff_eq.mp edgesRaw410]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw410)

private theorem strict410 :
    4 * codeD code410 < (Fintype.card code410.Vertex - 6) * codeC code410 :=
  MostafaFinal.strict_of_compact code410 adj410 witness410 scaled410 2
    adjChecked410.symm bfsRaw410 scoresRaw410 marginRaw410

private theorem decoded410 : decodeKey 4 [17, 288, 292, 560, 822] = some code410 := by
  have hserial : serialCode code410 = [17, 288, 292, 560, 822] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code410 (by decide) (by decide +kernel)

private def code411 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 1, 5].get⟩
private def adj411 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [9, 10, 14], [2, 6], [5, 7], [6, 8], [3, 7], [3, 4], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness411 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (6, 1), (7, 1), (8, 2), (7, 1), (6, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (0, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (5, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (1, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(8, 2), (7, 2), (6, 2), (5, 2), (3, 2), (7, 2), (8, 4), (7, 2), (6, 2), (4, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (2, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled411 : Vector Nat 15 := #v[0, 52, 146, 216, 188, 34, 12, 22, 54, 192, 62, 26, 8, 26, 62]
private def vertices411 : Vector code411.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code411.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code411.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code411.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code411.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code411.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code411.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code411.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code411.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code411.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code411.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code411.extra 4))⟩]
private def edges411 : List (code411.Vertex × code411.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code411.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code411.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code411.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code411.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code411.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code411.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code411.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code411.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code411.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code411.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code411.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code411.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code411.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code411.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code411.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code411.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code411.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code411.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code411.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code411.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code411.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code411.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw411 : bfsCheck 15 (adjData adj411) (witnessData witness411) = true :=
  Eq.refl true
private theorem scoresRaw411 : scoresCheck 15 4 (witnessData witness411) scaled411.toList = true :=
  Eq.refl true
private theorem marginRaw411 : marginCheck 15 (adjData adj411) scaled411.toList = true :=
  Eq.refl true
private theorem increasingRaw411 : increasing (vertices411.toList.map (vertexKey code411)) = true :=
  Eq.refl true
private theorem edgesRaw411 : ((orderedEdges code411) == edges411) = true :=
  Eq.refl true
private theorem adjRaw411 :
    ((predecessorsFrom code411 vertices411 edges411).toList == adj411.toList) = true :=
  Eq.refl true

private theorem adjChecked411 :
    (letI := codeOrder code411; indexedPredecessors code411.graph) = adj411 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code411 vertices411 increasingRaw411,
    beq_iff_eq.mp edgesRaw411]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw411)

private theorem strict411 :
    4 * codeD code411 < (Fintype.card code411.Vertex - 6) * codeC code411 :=
  MostafaFinal.strict_of_compact code411 adj411 witness411 scaled411 4
    adjChecked411.symm bfsRaw411 scoresRaw411 marginRaw411

private theorem decoded411 : decodeKey 4 [17, 288, 292, 561, 821] = some code411 := by
  have hserial : serialCode code411 = [17, 288, 292, 561, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code411 (by decide) (by decide +kernel)

private def code412 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 2, 4].get⟩
private def adj412 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [10, 11, 14], [2, 6], [5, 7], [6, 8], [3, 7], [3, 10], [4, 9], [4, 12], [11, 13], [12, 14], [4, 13]]
private def witness412 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (6, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled412 : Vector Nat 15 := #v[0, 26, 73, 108, 82, 17, 6, 11, 27, 96, 90, 22, 2, 2, 22]
private def vertices412 : Vector code412.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code412.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code412.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code412.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code412.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code412.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code412.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code412.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code412.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code412.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code412.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code412.extra 4))⟩]
private def edges412 : List (code412.Vertex × code412.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code412.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code412.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code412.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code412.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code412.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code412.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code412.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code412.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code412.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code412.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code412.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code412.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code412.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code412.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code412.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code412.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code412.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code412.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code412.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code412.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code412.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code412.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw412 : bfsCheck 15 (adjData adj412) (witnessData witness412) = true :=
  Eq.refl true
private theorem scoresRaw412 : scoresCheck 15 2 (witnessData witness412) scaled412.toList = true :=
  Eq.refl true
private theorem marginRaw412 : marginCheck 15 (adjData adj412) scaled412.toList = true :=
  Eq.refl true
private theorem increasingRaw412 : increasing (vertices412.toList.map (vertexKey code412)) = true :=
  Eq.refl true
private theorem edgesRaw412 : ((orderedEdges code412) == edges412) = true :=
  Eq.refl true
private theorem adjRaw412 :
    ((predecessorsFrom code412 vertices412 edges412).toList == adj412.toList) = true :=
  Eq.refl true

private theorem adjChecked412 :
    (letI := codeOrder code412; indexedPredecessors code412.graph) = adj412 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code412 vertices412 increasingRaw412,
    beq_iff_eq.mp edgesRaw412]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw412)

private theorem strict412 :
    4 * codeD code412 < (Fintype.card code412.Vertex - 6) * codeC code412 :=
  MostafaFinal.strict_of_compact code412 adj412 witness412 scaled412 2
    adjChecked412.symm bfsRaw412 scoresRaw412 marginRaw412

private theorem decoded412 : decodeKey 4 [17, 288, 292, 562, 820] = some code412 := by
  have hserial : serialCode code412 = [17, 288, 292, 562, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code412 (by decide) (by decide +kernel)

private def code413 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 4, 3, 3].get⟩
private def adj413 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 8, 9], [11, 12, 14], [2, 6], [5, 7], [6, 8], [3, 7], [3, 10], [9, 11], [4, 10], [4, 13], [12, 14], [4, 13]]
private def witness413 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (7, 1), (3, 1), (4, 1), (5, 2), (4, 1), (4, 1), (5, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (6, 1), (2, 1), (3, 1), (4, 2), (3, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (5, 1), (1, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (4, 1), (2, 1), (3, 2), (2, 1), (1, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (5, 1), (4, 1), (0, 1), (6, 1), (7, 2), (6, 1), (5, 1), (3, 1), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (6, 1), (0, 1), (1, 1), (2, 1), (3, 2), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 2), (7, 2), (1, 1), (0, 1), (1, 1), (2, 1), (4, 2), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(5, 2), (4, 2), (3, 2), (2, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (5, 1), (3, 2), (2, 1), (1, 1), (0, 1), (2, 1), (3, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (3, 1), (3, 1), (4, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1), (3, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (1, 1), (5, 1), (6, 2), (5, 1), (4, 1), (2, 1), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(9, 2), (8, 2), (7, 2), (6, 2), (2, 2), (8, 2), (9, 4), (8, 2), (7, 2), (5, 2), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(8, 1), (7, 1), (6, 1), (5, 1), (1, 1), (7, 1), (8, 2), (7, 1), (6, 1), (4, 1), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled413 : Vector Nat 15 := #v[0, 52, 146, 216, 134, 34, 12, 22, 54, 192, 180, 160, 24, 2, 24]
private def vertices413 : Vector code413.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code413.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code413.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code413.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code413.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code413.extra 2))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code413.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code413.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code413.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code413.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code413.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code413.extra 4))⟩]
private def edges413 : List (code413.Vertex × code413.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code413.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code413.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code413.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code413.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code413.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code413.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code413.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code413.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code413.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code413.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code413.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code413.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code413.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code413.extra 3))⟩, Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code413.extra 3))⟩), (Sum.inr ⟨3, (⟨2, by decide⟩ : Fin (code413.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code413.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code413.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code413.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code413.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code413.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code413.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw413 : bfsCheck 15 (adjData adj413) (witnessData witness413) = true :=
  Eq.refl true
private theorem scoresRaw413 : scoresCheck 15 4 (witnessData witness413) scaled413.toList = true :=
  Eq.refl true
private theorem marginRaw413 : marginCheck 15 (adjData adj413) scaled413.toList = true :=
  Eq.refl true
private theorem increasingRaw413 : increasing (vertices413.toList.map (vertexKey code413)) = true :=
  Eq.refl true
private theorem edgesRaw413 : ((orderedEdges code413) == edges413) = true :=
  Eq.refl true
private theorem adjRaw413 :
    ((predecessorsFrom code413 vertices413 edges413).toList == adj413.toList) = true :=
  Eq.refl true

private theorem adjChecked413 :
    (letI := codeOrder code413; indexedPredecessors code413.graph) = adj413 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code413 vertices413 increasingRaw413,
    beq_iff_eq.mp edgesRaw413]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw413)

private theorem strict413 :
    4 * codeD code413 < (Fintype.card code413.Vertex - 6) * codeC code413 :=
  MostafaFinal.strict_of_compact code413 adj413 witness413 scaled413 4
    adjChecked413.symm bfsRaw413 scoresRaw413 marginRaw413

private theorem decoded413 : decodeKey 4 [17, 288, 292, 563, 819] = some code413 := by
  have hserial : serialCode code413 = [17, 288, 292, 563, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code413 (by decide) (by decide +kernel)

private def code414 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[1, 0, 5, 0, 5].get⟩
private def adj414 : Vector (List (Fin 15)) 15 := #v[[1], [0, 2], [1, 3, 5], [2, 4, 9], [3, 10, 14], [2, 6], [5, 7], [6, 8], [7, 9], [3, 8], [4, 11], [10, 12], [11, 13], [12, 14], [4, 13]]
private def witness414 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (3, 1), (4, 1), (5, 1), (5, 1), (4, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (3, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (3, 1), (4, 1), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1), (5, 1), (6, 1), (7, 2), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1), (4, 1), (5, 1), (6, 2), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 1), (3, 1), (2, 1), (1, 1), (0, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(7, 2), (6, 2), (5, 2), (4, 2), (3, 2), (6, 2), (7, 2), (7, 2), (6, 2), (5, 2), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(6, 1), (5, 1), (4, 1), (3, 1), (2, 1), (5, 1), (6, 1), (6, 1), (5, 1), (4, 1), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(5, 1), (4, 1), (3, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1), (3, 1), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled414 : Vector Nat 15 := #v[0, 26, 78, 110, 94, 26, 10, 6, 18, 34, 31, 13, 4, 13, 31]
private def vertices414 : Vector code414.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code414.extra 0))⟩, Sum.inl 1, Sum.inl 2, Sum.inl 3, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code414.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code414.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code414.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code414.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code414.extra 2))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code414.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code414.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code414.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code414.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code414.extra 4))⟩]
private def edges414 : List (code414.Vertex × code414.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code414.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code414.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code414.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code414.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code414.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code414.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code414.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code414.extra 2))⟩, Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code414.extra 2))⟩), (Sum.inr ⟨2, (⟨3, by decide⟩ : Fin (code414.extra 2))⟩, Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code414.extra 2))⟩), (Sum.inr ⟨2, (⟨4, by decide⟩ : Fin (code414.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code414.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code414.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code414.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code414.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code414.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code414.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code414.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code414.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code414.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code414.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw414 : bfsCheck 15 (adjData adj414) (witnessData witness414) = true :=
  Eq.refl true
private theorem scoresRaw414 : scoresCheck 15 2 (witnessData witness414) scaled414.toList = true :=
  Eq.refl true
private theorem marginRaw414 : marginCheck 15 (adjData adj414) scaled414.toList = true :=
  Eq.refl true
private theorem increasingRaw414 : increasing (vertices414.toList.map (vertexKey code414)) = true :=
  Eq.refl true
private theorem edgesRaw414 : ((orderedEdges code414) == edges414) = true :=
  Eq.refl true
private theorem adjRaw414 :
    ((predecessorsFrom code414 vertices414 edges414).toList == adj414.toList) = true :=
  Eq.refl true

private theorem adjChecked414 :
    (letI := codeOrder code414; indexedPredecessors code414.graph) = adj414 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code414 vertices414 increasingRaw414,
    beq_iff_eq.mp edgesRaw414]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw414)

private theorem strict414 :
    4 * codeD code414 < (Fintype.card code414.Vertex - 6) * codeC code414 :=
  MostafaFinal.strict_of_compact code414 adj414 witness414 scaled414 2
    adjChecked414.symm bfsRaw414 scoresRaw414 marginRaw414

private theorem decoded414 : decodeKey 4 [17, 288, 293, 560, 821] = some code414 := by
  have hserial : serialCode code414 = [17, 288, 293, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code414 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [17, 288, 292, 560, 822],
  [17, 288, 292, 561, 821],
  [17, 288, 292, 562, 820],
  [17, 288, 292, 563, 819],
  [17, 288, 293, 560, 821]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code410, code411, code412, code413, code414] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded410, decoded411, decoded412, decoded413, decoded414]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict410
  · exact strict411
  · exact strict412
  · exact strict413
  · exact strict414

end ScoreK4From0410To0415
