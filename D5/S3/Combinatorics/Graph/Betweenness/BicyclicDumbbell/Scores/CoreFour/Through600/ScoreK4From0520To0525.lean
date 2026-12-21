/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0520To0525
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

namespace ScoreK4From0520To0525

private def code520 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 1, 1, 0, 5].get⟩
private def adj520 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 6, 8], [2, 4], [4, 10, 14], [3, 9], [2, 4], [2, 7], [6, 11], [10, 12], [11, 13], [12, 14], [6, 13]]
private def witness520 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 2), (6, 1), (8, 2), (3, 1), (6, 1), (4, 1), (9, 2), (10, 2), (11, 4), (10, 2), (9, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 2), (5, 1), (7, 2), (2, 1), (5, 1), (3, 1), (8, 2), (9, 2), (10, 4), (9, 2), (8, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (1, 1), (3, 2), (2, 1), (1, 1), (1, 1), (4, 2), (5, 2), (6, 4), (5, 2), (4, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (6, 2), (1, 1), (4, 1), (2, 1), (7, 2), (8, 2), (9, 4), (8, 2), (7, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (0, 1), (1, 1), (1, 1), (4, 2), (1, 1), (3, 2), (2, 1), (3, 1), (4, 2), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 2), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (0, 1), (5, 2), (2, 1), (4, 2), (1, 1), (2, 1), (3, 2), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (5, 2), (0, 1), (3, 1), (1, 1), (6, 2), (7, 2), (8, 4), (7, 2), (6, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (2, 1), (3, 1), (0, 1), (2, 1), (3, 1), (4, 1), (5, 2), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (4, 2), (1, 1), (2, 1), (0, 1), (5, 2), (6, 2), (7, 4), (6, 2), (5, 2)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (5, 2), (0, 1), (1, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (3, 1), (4, 1), (2, 1), (7, 2), (4, 1), (6, 2), (1, 1), (0, 1), (1, 1), (2, 1), (3, 2)], #v[(11, 4), (10, 4), (6, 4), (9, 4), (4, 2), (5, 2), (3, 2), (8, 4), (5, 2), (7, 4), (2, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (3, 1), (4, 1), (2, 1), (7, 2), (4, 1), (6, 2), (3, 2), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (5, 2), (2, 1), (3, 2), (2, 1), (1, 1), (0, 1)]]
private def scaled520 : Vector Nat 15 := #v[0, 52, 182, 96, 194, 84, 188, 132, 84, 160, 62, 26, 8, 26, 62]
private def vertices520 : Vector code520.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code520.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code520.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code520.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code520.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code520.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code520.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code520.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code520.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code520.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code520.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code520.extra 4))⟩]
private def edges520 : List (code520.Vertex × code520.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code520.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code520.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code520.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code520.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code520.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code520.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code520.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code520.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code520.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code520.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code520.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code520.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code520.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code520.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code520.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code520.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code520.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code520.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code520.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code520.extra 4))⟩, Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code520.extra 4))⟩), (Sum.inr ⟨4, (⟨4, by decide⟩ : Fin (code520.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw520 : bfsCheck 15 (adjData adj520) (witnessData witness520) = true :=
  Eq.refl true
private theorem scoresRaw520 : scoresCheck 15 4 (witnessData witness520) scaled520.toList = true :=
  Eq.refl true
private theorem marginRaw520 : marginCheck 15 (adjData adj520) scaled520.toList = true :=
  Eq.refl true
private theorem increasingRaw520 : increasing (vertices520.toList.map (vertexKey code520)) = true :=
  Eq.refl true
private theorem edgesRaw520 : ((orderedEdges code520) == edges520) = true :=
  Eq.refl true
private theorem adjRaw520 :
    ((predecessorsFrom code520 vertices520 edges520).toList == adj520.toList) = true :=
  Eq.refl true

private theorem adjChecked520 :
    (letI := codeOrder code520; indexedPredecessors code520.graph) = adj520 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code520 vertices520 increasingRaw520,
    beq_iff_eq.mp edgesRaw520]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw520)

private theorem strict520 :
    4 * codeD code520 < (Fintype.card code520.Vertex - 6) * codeC code520 :=
  MostafaFinal.strict_of_compact code520 adj520 witness520 scaled520 4
    adjChecked520.symm bfsRaw520 scoresRaw520 marginRaw520

private theorem decoded520 : decodeKey 4 [20, 289, 289, 560, 821] = some code520 := by
  have hserial : serialCode code520 = [20, 289, 289, 560, 821] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code520 (by decide) (by decide +kernel)

private def code521 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 1, 1, 1, 4].get⟩
private def adj521 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 8, 10], [2, 4], [10, 11, 14], [3, 9], [2, 4], [2, 7], [4, 6], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness521 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 2), (6, 1), (9, 2), (3, 1), (6, 1), (4, 1), (8, 2), (10, 2), (11, 2), (11, 2), (10, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 2), (5, 1), (8, 2), (2, 1), (5, 1), (3, 1), (7, 2), (9, 2), (10, 2), (10, 2), (9, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (1, 1), (4, 2), (2, 1), (1, 1), (1, 1), (3, 2), (5, 2), (6, 2), (6, 2), (5, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (7, 2), (1, 1), (4, 1), (2, 1), (6, 2), (8, 2), (9, 2), (9, 2), (8, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (0, 1), (1, 1), (2, 1), (4, 2), (1, 1), (3, 2), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 2), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (0, 1), (6, 2), (3, 1), (5, 2), (1, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (6, 2), (0, 1), (3, 1), (1, 1), (5, 2), (7, 2), (8, 2), (8, 2), (7, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (3, 1), (3, 1), (0, 1), (2, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (5, 2), (1, 1), (2, 1), (0, 1), (4, 2), (6, 2), (7, 2), (7, 2), (6, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (1, 1), (5, 2), (2, 1), (4, 2), (0, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (3, 1), (4, 1), (1, 1), (7, 2), (4, 1), (6, 2), (2, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(11, 2), (10, 2), (6, 2), (9, 2), (4, 1), (5, 1), (2, 1), (8, 2), (5, 1), (7, 2), (3, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(11, 2), (10, 2), (6, 2), (9, 2), (4, 1), (5, 1), (2, 1), (8, 2), (5, 1), (7, 2), (3, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (3, 1), (4, 1), (1, 1), (7, 2), (4, 1), (6, 2), (2, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled521 : Vector Nat 15 := #v[0, 26, 91, 48, 97, 42, 82, 66, 42, 80, 90, 22, 2, 2, 22]
private def vertices521 : Vector code521.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code521.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code521.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code521.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code521.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code521.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code521.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code521.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code521.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code521.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code521.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code521.extra 4))⟩]
private def edges521 : List (code521.Vertex × code521.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code521.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code521.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code521.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code521.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code521.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code521.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code521.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code521.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code521.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code521.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code521.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code521.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code521.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code521.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code521.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code521.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code521.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code521.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code521.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code521.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code521.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code521.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw521 : bfsCheck 15 (adjData adj521) (witnessData witness521) = true :=
  Eq.refl true
private theorem scoresRaw521 : scoresCheck 15 2 (witnessData witness521) scaled521.toList = true :=
  Eq.refl true
private theorem marginRaw521 : marginCheck 15 (adjData adj521) scaled521.toList = true :=
  Eq.refl true
private theorem increasingRaw521 : increasing (vertices521.toList.map (vertexKey code521)) = true :=
  Eq.refl true
private theorem edgesRaw521 : ((orderedEdges code521) == edges521) = true :=
  Eq.refl true
private theorem adjRaw521 :
    ((predecessorsFrom code521 vertices521 edges521).toList == adj521.toList) = true :=
  Eq.refl true

private theorem adjChecked521 :
    (letI := codeOrder code521; indexedPredecessors code521.graph) = adj521 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code521 vertices521 increasingRaw521,
    beq_iff_eq.mp edgesRaw521]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw521)

private theorem strict521 :
    4 * codeD code521 < (Fintype.card code521.Vertex - 6) * codeC code521 :=
  MostafaFinal.strict_of_compact code521 adj521 witness521 scaled521 2
    adjChecked521.symm bfsRaw521 scoresRaw521 marginRaw521

private theorem decoded521 : decodeKey 4 [20, 289, 289, 561, 820] = some code521 := by
  have hserial : serialCode code521 = [20, 289, 289, 561, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code521 (by decide) (by decide +kernel)

private def code522 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 1, 1, 2, 3].get⟩
private def adj522 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 9], [1, 7], [5, 8, 10], [2, 4], [11, 12, 14], [3, 9], [2, 4], [2, 7], [4, 11], [6, 10], [6, 13], [12, 14], [6, 13]]
private def witness522 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 2), (6, 1), (10, 2), (3, 1), (6, 1), (4, 1), (8, 2), (9, 2), (11, 2), (12, 4), (11, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 2), (5, 1), (9, 2), (2, 1), (5, 1), (3, 1), (7, 2), (8, 2), (10, 2), (11, 4), (10, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 2), (1, 1), (5, 2), (2, 1), (1, 1), (1, 1), (3, 2), (4, 2), (6, 2), (7, 4), (6, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 2), (4, 1), (8, 2), (1, 1), (4, 1), (2, 1), (6, 2), (7, 2), (9, 2), (10, 4), (9, 2)], #v[(7, 2), (6, 2), (2, 2), (5, 2), (0, 1), (1, 1), (3, 1), (4, 2), (1, 1), (3, 2), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (4, 1), (3, 1), (2, 2), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (3, 1), (4, 1), (0, 1), (7, 2), (4, 1), (6, 2), (2, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 2), (3, 1), (7, 2), (0, 1), (3, 1), (1, 1), (5, 2), (6, 2), (8, 2), (9, 4), (8, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (4, 1), (3, 1), (0, 1), (2, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 2), (2, 1), (6, 2), (1, 1), (2, 1), (0, 1), (4, 2), (5, 2), (7, 2), (8, 4), (7, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (2, 1), (5, 2), (2, 1), (4, 2), (0, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (2, 1), (3, 1), (1, 1), (6, 2), (3, 1), (5, 2), (1, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(11, 2), (10, 2), (6, 2), (9, 2), (4, 1), (5, 1), (1, 1), (8, 2), (5, 1), (7, 2), (3, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(12, 4), (11, 4), (7, 4), (10, 4), (5, 2), (6, 2), (2, 2), (9, 4), (6, 2), (8, 4), (4, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(11, 2), (10, 2), (6, 2), (9, 2), (4, 1), (5, 1), (1, 1), (8, 2), (5, 1), (7, 2), (3, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled522 : Vector Nat 15 := #v[0, 52, 182, 96, 194, 84, 134, 132, 84, 160, 180, 160, 24, 2, 24]
private def vertices522 : Vector code522.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code522.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code522.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code522.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code522.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code522.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code522.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code522.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code522.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code522.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code522.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code522.extra 4))⟩]
private def edges522 : List (code522.Vertex × code522.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code522.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code522.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code522.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code522.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code522.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code522.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code522.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code522.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code522.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code522.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code522.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code522.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code522.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code522.extra 3))⟩, Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code522.extra 3))⟩), (Sum.inr ⟨3, (⟨1, by decide⟩ : Fin (code522.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code522.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code522.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code522.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code522.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code522.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code522.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw522 : bfsCheck 15 (adjData adj522) (witnessData witness522) = true :=
  Eq.refl true
private theorem scoresRaw522 : scoresCheck 15 4 (witnessData witness522) scaled522.toList = true :=
  Eq.refl true
private theorem marginRaw522 : marginCheck 15 (adjData adj522) scaled522.toList = true :=
  Eq.refl true
private theorem increasingRaw522 : increasing (vertices522.toList.map (vertexKey code522)) = true :=
  Eq.refl true
private theorem edgesRaw522 : ((orderedEdges code522) == edges522) = true :=
  Eq.refl true
private theorem adjRaw522 :
    ((predecessorsFrom code522 vertices522 edges522).toList == adj522.toList) = true :=
  Eq.refl true

private theorem adjChecked522 :
    (letI := codeOrder code522; indexedPredecessors code522.graph) = adj522 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code522 vertices522 increasingRaw522,
    beq_iff_eq.mp edgesRaw522]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw522)

private theorem strict522 :
    4 * codeD code522 < (Fintype.card code522.Vertex - 6) * codeC code522 :=
  MostafaFinal.strict_of_compact code522 adj522 witness522 scaled522 4
    adjChecked522.symm bfsRaw522 scoresRaw522 marginRaw522

private theorem decoded522 : decodeKey 4 [20, 289, 289, 562, 819] = some code522 := by
  have hserial : serialCode code522 = [20, 289, 289, 562, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code522 (by decide) (by decide +kernel)

private def code523 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 1, 2, 0, 4].get⟩
private def adj523 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 6, 9], [2, 4], [4, 11, 14], [3, 10], [2, 9], [4, 8], [2, 7], [6, 12], [11, 13], [12, 14], [6, 13]]
private def witness523 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (4, 1), (9, 1), (10, 1), (10, 1), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (3, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (1, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (2, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (2, 1), (1, 1), (3, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (2, 1), (2, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (0, 1), (5, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (1, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (0, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (4, 1), (3, 1), (5, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 1), (9, 1), (5, 1), (8, 1), (3, 1), (4, 1), (2, 1), (7, 1), (5, 1), (4, 1), (6, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (5, 1), (8, 1), (3, 1), (4, 1), (2, 1), (7, 1), (5, 1), (4, 1), (6, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (4, 1), (3, 1), (5, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled523 : Vector Nat 15 := #v[0, 13, 46, 24, 46, 36, 41, 33, 6, 6, 40, 11, 1, 1, 11]
private def vertices523 : Vector code523.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code523.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code523.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code523.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code523.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code523.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code523.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code523.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code523.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code523.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code523.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code523.extra 4))⟩]
private def edges523 : List (code523.Vertex × code523.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code523.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code523.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code523.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code523.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code523.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code523.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code523.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code523.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code523.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code523.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code523.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code523.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code523.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code523.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code523.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code523.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code523.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code523.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code523.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code523.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code523.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code523.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw523 : bfsCheck 15 (adjData adj523) (witnessData witness523) = true :=
  Eq.refl true
private theorem scoresRaw523 : scoresCheck 15 1 (witnessData witness523) scaled523.toList = true :=
  Eq.refl true
private theorem marginRaw523 : marginCheck 15 (adjData adj523) scaled523.toList = true :=
  Eq.refl true
private theorem increasingRaw523 : increasing (vertices523.toList.map (vertexKey code523)) = true :=
  Eq.refl true
private theorem edgesRaw523 : ((orderedEdges code523) == edges523) = true :=
  Eq.refl true
private theorem adjRaw523 :
    ((predecessorsFrom code523 vertices523 edges523).toList == adj523.toList) = true :=
  Eq.refl true

private theorem adjChecked523 :
    (letI := codeOrder code523; indexedPredecessors code523.graph) = adj523 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code523 vertices523 increasingRaw523,
    beq_iff_eq.mp edgesRaw523]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw523)

private theorem strict523 :
    4 * codeD code523 < (Fintype.card code523.Vertex - 6) * codeC code523 :=
  MostafaFinal.strict_of_compact code523 adj523 witness523 scaled523 1
    adjChecked523.symm bfsRaw523 scoresRaw523 marginRaw523

private theorem decoded523 : decodeKey 4 [20, 289, 290, 560, 820] = some code523 := by
  have hserial : serialCode code523 = [20, 289, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code523 (by decide) (by decide +kernel)

private def code524 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 1, 2, 1, 3].get⟩
private def adj524 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 10], [1, 7], [5, 9, 11], [2, 4], [11, 12, 14], [3, 10], [2, 9], [4, 8], [2, 7], [4, 6], [6, 13], [12, 14], [6, 13]]
private def witness524 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (9, 1), (3, 1), (6, 1), (7, 1), (4, 1), (8, 1), (10, 1), (11, 2), (10, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (8, 1), (2, 1), (5, 1), (6, 1), (3, 1), (7, 1), (9, 1), (10, 2), (9, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (4, 1), (2, 1), (1, 1), (2, 1), (1, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (7, 1), (1, 1), (4, 1), (5, 1), (2, 1), (6, 1), (8, 1), (9, 2), (8, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 1), (4, 1), (2, 1), (1, 1), (3, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (2, 1), (2, 1), (2, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (0, 1), (6, 1), (4, 1), (3, 1), (5, 1), (1, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (6, 1), (0, 1), (3, 1), (4, 1), (1, 1), (5, 1), (7, 1), (8, 2), (7, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (4, 1), (3, 1), (0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 2), (5, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (2, 1), (3, 1), (4, 1), (1, 1), (0, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (5, 1), (1, 1), (2, 1), (3, 1), (0, 1), (4, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (1, 1), (5, 1), (3, 1), (2, 1), (4, 1), (0, 1), (2, 1), (3, 2), (2, 1)], #v[(10, 1), (9, 1), (5, 1), (8, 1), (3, 1), (4, 1), (1, 1), (7, 1), (5, 1), (4, 1), (6, 1), (2, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 2), (10, 2), (6, 2), (9, 2), (4, 2), (5, 2), (2, 2), (8, 2), (6, 2), (5, 2), (7, 2), (3, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 1), (9, 1), (5, 1), (8, 1), (3, 1), (4, 1), (1, 1), (7, 1), (5, 1), (4, 1), (6, 1), (2, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled524 : Vector Nat 15 := #v[0, 26, 92, 48, 92, 72, 67, 66, 12, 12, 80, 80, 12, 1, 12]
private def vertices524 : Vector code524.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code524.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code524.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code524.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code524.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code524.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code524.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code524.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code524.extra 3))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code524.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code524.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code524.extra 4))⟩]
private def edges524 : List (code524.Vertex × code524.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code524.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code524.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code524.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code524.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code524.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code524.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code524.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code524.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code524.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code524.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code524.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code524.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code524.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code524.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code524.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code524.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code524.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code524.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code524.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code524.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code524.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code524.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw524 : bfsCheck 15 (adjData adj524) (witnessData witness524) = true :=
  Eq.refl true
private theorem scoresRaw524 : scoresCheck 15 2 (witnessData witness524) scaled524.toList = true :=
  Eq.refl true
private theorem marginRaw524 : marginCheck 15 (adjData adj524) scaled524.toList = true :=
  Eq.refl true
private theorem increasingRaw524 : increasing (vertices524.toList.map (vertexKey code524)) = true :=
  Eq.refl true
private theorem edgesRaw524 : ((orderedEdges code524) == edges524) = true :=
  Eq.refl true
private theorem adjRaw524 :
    ((predecessorsFrom code524 vertices524 edges524).toList == adj524.toList) = true :=
  Eq.refl true

private theorem adjChecked524 :
    (letI := codeOrder code524; indexedPredecessors code524.graph) = adj524 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code524 vertices524 increasingRaw524,
    beq_iff_eq.mp edgesRaw524]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw524)

private theorem strict524 :
    4 * codeD code524 < (Fintype.card code524.Vertex - 6) * codeC code524 :=
  MostafaFinal.strict_of_compact code524 adj524 witness524 scaled524 2
    adjChecked524.symm bfsRaw524 scoresRaw524 marginRaw524

private theorem decoded524 : decodeKey 4 [20, 289, 290, 561, 819] = some code524 := by
  have hserial : serialCode code524 = [20, 289, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code524 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [20, 289, 289, 560, 821],
  [20, 289, 289, 561, 820],
  [20, 289, 289, 562, 819],
  [20, 289, 290, 560, 820],
  [20, 289, 290, 561, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code520, code521, code522, code523, code524] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded520, decoded521, decoded522, decoded523, decoded524]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict520
  · exact strict521
  · exact strict522
  · exact strict523
  · exact strict524

end ScoreK4From0520To0525
