/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Scores/CoreFour/Through600/ScoreK4From0525To0530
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

namespace ScoreK4From0525To0530

private def code525 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 1, 3, 0, 3].get⟩
private def adj525 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 8, 11], [1, 7], [5, 6, 10], [2, 4], [4, 12, 14], [3, 11], [2, 9], [8, 10], [4, 9], [2, 7], [6, 13], [12, 14], [6, 13]]
private def witness525 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (7, 1), (6, 1), (8, 1), (3, 1), (6, 1), (7, 1), (8, 2), (4, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (6, 1), (5, 1), (7, 1), (2, 1), (5, 1), (6, 1), (7, 2), (3, 1), (8, 1), (9, 2), (8, 1)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (2, 1), (1, 1), (3, 1), (2, 1), (1, 1), (2, 1), (3, 2), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (5, 1), (4, 1), (6, 1), (1, 1), (4, 1), (5, 1), (6, 2), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (1, 1), (4, 1), (3, 2), (2, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (1, 1), (0, 1), (2, 1), (3, 1), (2, 1), (3, 2), (2, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(8, 1), (7, 1), (3, 1), (6, 1), (1, 1), (2, 1), (0, 1), (5, 1), (4, 2), (3, 1), (2, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (4, 1), (3, 1), (5, 1), (0, 1), (3, 1), (4, 1), (5, 2), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (3, 2), (2, 1), (4, 2), (3, 1), (0, 1), (1, 1), (2, 1), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (2, 1), (3, 2), (3, 1), (4, 1), (1, 1), (0, 1), (1, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (1, 1), (2, 1), (2, 1), (5, 2), (2, 1), (1, 1), (0, 1), (4, 2), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (1, 1), (2, 1), (3, 1), (4, 2), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (5, 2), (4, 1), (3, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (3, 2), (4, 2), (2, 2), (7, 2), (6, 4), (5, 2), (4, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (4, 1), (7, 1), (2, 1), (3, 1), (1, 1), (6, 1), (5, 2), (4, 1), (3, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled525 : Vector Nat 15 := #v[0, 52, 196, 96, 178, 142, 134, 132, 38, 26, 32, 160, 24, 2, 24]
private def vertices525 : Vector code525.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code525.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code525.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code525.extra 1))⟩, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code525.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code525.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code525.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code525.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code525.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code525.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code525.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code525.extra 4))⟩]
private def edges525 : List (code525.Vertex × code525.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code525.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code525.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code525.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code525.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code525.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code525.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code525.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code525.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code525.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code525.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code525.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code525.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code525.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code525.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code525.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code525.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code525.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code525.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code525.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code525.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code525.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code525.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw525 : bfsCheck 15 (adjData adj525) (witnessData witness525) = true :=
  Eq.refl true
private theorem scoresRaw525 : scoresCheck 15 4 (witnessData witness525) scaled525.toList = true :=
  Eq.refl true
private theorem marginRaw525 : marginCheck 15 (adjData adj525) scaled525.toList = true :=
  Eq.refl true
private theorem increasingRaw525 : increasing (vertices525.toList.map (vertexKey code525)) = true :=
  Eq.refl true
private theorem edgesRaw525 : ((orderedEdges code525) == edges525) = true :=
  Eq.refl true
private theorem adjRaw525 :
    ((predecessorsFrom code525 vertices525 edges525).toList == adj525.toList) = true :=
  Eq.refl true

private theorem adjChecked525 :
    (letI := codeOrder code525; indexedPredecessors code525.graph) = adj525 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code525 vertices525 increasingRaw525,
    beq_iff_eq.mp edgesRaw525]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw525)

private theorem strict525 :
    4 * codeD code525 < (Fintype.card code525.Vertex - 6) * codeC code525 :=
  MostafaFinal.strict_of_compact code525 adj525 witness525 scaled525 4
    adjChecked525.symm bfsRaw525 scoresRaw525 marginRaw525

private theorem decoded525 : decodeKey 4 [20, 289, 291, 560, 819] = some code525 := by
  have hserial : serialCode code525 = [20, 289, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code525 (by decide) (by decide +kernel)

private def code526 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[4, 2, 2, 0, 3].get⟩
private def adj526 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [5, 9, 11], [1, 8], [6, 7, 10], [2, 7], [4, 12, 14], [4, 5], [3, 11], [2, 10], [4, 9], [2, 8], [6, 13], [12, 14], [6, 13]]
private def witness526 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (5, 1), (2, 1), (8, 2), (6, 1), (9, 2), (7, 1), (3, 1), (6, 1), (7, 1), (4, 1), (10, 2), (11, 4), (10, 2)], #v[(1, 1), (0, 1), (4, 1), (1, 1), (7, 2), (5, 1), (8, 2), (6, 1), (2, 1), (5, 1), (6, 1), (3, 1), (9, 2), (10, 4), (9, 2)], #v[(5, 1), (4, 1), (0, 1), (3, 1), (3, 2), (1, 1), (4, 2), (2, 1), (2, 1), (1, 1), (2, 1), (1, 1), (5, 2), (6, 4), (5, 2)], #v[(2, 1), (1, 1), (3, 1), (0, 1), (6, 2), (4, 1), (7, 2), (5, 1), (1, 1), (4, 1), (5, 1), (2, 1), (8, 2), (9, 4), (8, 2)], #v[(8, 2), (7, 2), (3, 2), (6, 2), (0, 1), (2, 1), (1, 1), (1, 1), (5, 2), (2, 1), (1, 1), (4, 2), (2, 1), (3, 2), (2, 1)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (0, 1), (3, 1), (1, 1), (3, 1), (2, 1), (3, 2), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(9, 2), (8, 2), (4, 2), (7, 2), (1, 1), (3, 1), (0, 1), (2, 1), (6, 2), (3, 1), (2, 1), (5, 2), (1, 1), (2, 2), (1, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (1, 1), (2, 1), (0, 1), (4, 1), (3, 2), (2, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(3, 1), (2, 1), (2, 1), (1, 1), (5, 2), (3, 1), (6, 2), (4, 1), (0, 1), (3, 1), (4, 1), (1, 1), (7, 2), (8, 4), (7, 2)], #v[(6, 1), (5, 1), (1, 1), (4, 1), (2, 1), (2, 1), (3, 1), (3, 2), (3, 1), (0, 1), (1, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(7, 1), (6, 1), (2, 1), (5, 1), (1, 1), (3, 2), (2, 1), (2, 1), (4, 1), (1, 1), (0, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (1, 1), (2, 1), (4, 2), (2, 1), (5, 2), (3, 1), (1, 1), (2, 1), (3, 1), (0, 1), (6, 2), (7, 4), (6, 2)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (2, 1), (4, 1), (1, 1), (3, 1), (7, 2), (4, 1), (3, 1), (6, 2), (0, 1), (1, 1), (2, 2)], #v[(11, 4), (10, 4), (6, 4), (9, 4), (3, 2), (5, 2), (2, 2), (4, 2), (8, 4), (5, 2), (4, 2), (7, 4), (1, 1), (0, 1), (1, 1)], #v[(10, 2), (9, 2), (5, 2), (8, 2), (2, 1), (4, 1), (1, 1), (3, 1), (7, 2), (4, 1), (3, 1), (6, 2), (2, 2), (1, 1), (0, 1)]]
private def scaled526 : Vector Nat 15 := #v[0, 52, 188, 96, 168, 86, 134, 82, 132, 86, 82, 160, 24, 2, 24]
private def vertices526 : Vector code526.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code526.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code526.extra 0))⟩, Sum.inl 2, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code526.extra 1))⟩, Sum.inl 3, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code526.extra 1))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code526.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code526.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code526.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code526.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code526.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code526.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code526.extra 4))⟩]
private def edges526 : List (code526.Vertex × code526.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code526.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code526.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code526.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code526.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code526.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code526.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code526.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code526.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code526.extra 1))⟩), (Sum.inr ⟨1, (⟨0, by decide⟩ : Fin (code526.extra 1))⟩, Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code526.extra 1))⟩), (Sum.inr ⟨1, (⟨1, by decide⟩ : Fin (code526.extra 1))⟩, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code526.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code526.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code526.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code526.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code526.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code526.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code526.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code526.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code526.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code526.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw526 : bfsCheck 15 (adjData adj526) (witnessData witness526) = true :=
  Eq.refl true
private theorem scoresRaw526 : scoresCheck 15 4 (witnessData witness526) scaled526.toList = true :=
  Eq.refl true
private theorem marginRaw526 : marginCheck 15 (adjData adj526) scaled526.toList = true :=
  Eq.refl true
private theorem increasingRaw526 : increasing (vertices526.toList.map (vertexKey code526)) = true :=
  Eq.refl true
private theorem edgesRaw526 : ((orderedEdges code526) == edges526) = true :=
  Eq.refl true
private theorem adjRaw526 :
    ((predecessorsFrom code526 vertices526 edges526).toList == adj526.toList) = true :=
  Eq.refl true

private theorem adjChecked526 :
    (letI := codeOrder code526; indexedPredecessors code526.graph) = adj526 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code526 vertices526 increasingRaw526,
    beq_iff_eq.mp edgesRaw526]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw526)

private theorem strict526 :
    4 * codeD code526 < (Fintype.card code526.Vertex - 6) * codeC code526 :=
  MostafaFinal.strict_of_compact code526 adj526 witness526 scaled526 4
    adjChecked526.symm bfsRaw526 scoresRaw526 marginRaw526

private theorem decoded526 : decodeKey 4 [20, 290, 290, 560, 819] = some code526 := by
  have hserial : serialCode code526 = [20, 290, 290, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code526 (by decide) (by decide +kernel)

private def code527 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[5, 0, 2, 0, 4].get⟩
private def adj527 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 10], [1, 6], [2, 5, 8], [4, 11, 14], [3, 9], [2, 8], [4, 7], [6, 10], [2, 9], [5, 12], [11, 13], [12, 14], [5, 13]]
private def witness527 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (8, 2), (4, 1), (5, 1), (9, 1), (10, 1), (10, 1), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (7, 2), (3, 1), (4, 1), (8, 1), (9, 1), (9, 1), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 2), (2, 1), (1, 1), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (6, 2), (2, 1), (3, 1), (7, 1), (8, 1), (8, 1), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 2), (1, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (5, 1), (3, 2), (2, 1), (4, 1), (3, 1), (1, 1), (2, 1), (2, 1), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (5, 2), (1, 1), (2, 1), (6, 1), (7, 1), (7, 1), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (3, 2), (4, 1), (0, 1), (1, 1), (3, 1), (2, 1), (4, 2), (5, 2), (5, 2), (4, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (2, 1), (5, 2), (1, 1), (0, 1), (4, 2), (3, 2), (3, 1), (4, 1), (4, 1), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 2), (0, 1), (1, 1), (5, 1), (6, 1), (6, 1), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 2), (1, 1), (0, 1), (4, 1), (5, 1), (5, 1), (4, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (4, 2), (3, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 1), (2, 1)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (3, 1), (2, 1), (7, 1), (5, 2), (4, 1), (6, 1), (5, 1), (1, 1), (0, 1), (1, 1), (2, 1)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (3, 1), (2, 1), (7, 1), (5, 2), (4, 1), (6, 1), (5, 1), (2, 1), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (4, 2), (3, 1), (5, 1), (4, 1), (2, 1), (2, 1), (1, 1), (0, 1)]]
private def scaled527 : Vector Nat 15 := #v[0, 26, 102, 48, 97, 82, 66, 7, 6, 80, 90, 22, 2, 2, 22]
private def vertices527 : Vector code527.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code527.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code527.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code527.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code527.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code527.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code527.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code527.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code527.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code527.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code527.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code527.extra 4))⟩]
private def edges527 : List (code527.Vertex × code527.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code527.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code527.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code527.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code527.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code527.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code527.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code527.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code527.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code527.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code527.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code527.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code527.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code527.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code527.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code527.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code527.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code527.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code527.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code527.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code527.extra 4))⟩, Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code527.extra 4))⟩), (Sum.inr ⟨4, (⟨3, by decide⟩ : Fin (code527.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw527 : bfsCheck 15 (adjData adj527) (witnessData witness527) = true :=
  Eq.refl true
private theorem scoresRaw527 : scoresCheck 15 2 (witnessData witness527) scaled527.toList = true :=
  Eq.refl true
private theorem marginRaw527 : marginCheck 15 (adjData adj527) scaled527.toList = true :=
  Eq.refl true
private theorem increasingRaw527 : increasing (vertices527.toList.map (vertexKey code527)) = true :=
  Eq.refl true
private theorem edgesRaw527 : ((orderedEdges code527) == edges527) = true :=
  Eq.refl true
private theorem adjRaw527 :
    ((predecessorsFrom code527 vertices527 edges527).toList == adj527.toList) = true :=
  Eq.refl true

private theorem adjChecked527 :
    (letI := codeOrder code527; indexedPredecessors code527.graph) = adj527 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code527 vertices527 increasingRaw527,
    beq_iff_eq.mp edgesRaw527]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw527)

private theorem strict527 :
    4 * codeD code527 < (Fintype.card code527.Vertex - 6) * codeC code527 :=
  MostafaFinal.strict_of_compact code527 adj527 witness527 scaled527 2
    adjChecked527.symm bfsRaw527 scoresRaw527 marginRaw527

private theorem decoded527 : decodeKey 4 [21, 288, 290, 560, 820] = some code527 := by
  have hserial : serialCode code527 = [21, 288, 290, 560, 820] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code527 (by decide) (by decide +kernel)

private def code528 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[5, 0, 2, 1, 3].get⟩
private def adj528 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 11], [1, 6], [2, 8, 10], [10, 12, 14], [3, 9], [2, 8], [4, 7], [6, 11], [4, 5], [2, 9], [5, 13], [12, 14], [5, 13]]
private def witness528 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (9, 1), (3, 1), (7, 1), (8, 2), (4, 1), (8, 1), (5, 1), (10, 1), (11, 2), (10, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (8, 1), (2, 1), (6, 1), (7, 2), (3, 1), (7, 1), (4, 1), (9, 1), (10, 2), (9, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (3, 1), (3, 1), (1, 1), (2, 2), (2, 1), (2, 1), (1, 1), (4, 1), (5, 2), (4, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (7, 1), (1, 1), (5, 1), (6, 2), (2, 1), (6, 1), (3, 1), (8, 1), (9, 2), (8, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (2, 1), (4, 1), (2, 2), (1, 1), (3, 1), (1, 1), (2, 1), (3, 1), (4, 2), (3, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (0, 1), (6, 1), (4, 2), (3, 1), (5, 1), (1, 1), (4, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (6, 1), (0, 1), (4, 1), (5, 2), (1, 1), (5, 1), (2, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 2), (4, 2), (4, 1), (0, 1), (1, 1), (3, 1), (3, 2), (2, 1), (5, 2), (6, 4), (5, 2)], #v[(8, 2), (7, 2), (2, 2), (6, 2), (1, 1), (3, 1), (5, 2), (1, 1), (0, 1), (4, 2), (2, 1), (3, 2), (4, 1), (5, 2), (4, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (5, 1), (1, 1), (3, 1), (4, 2), (0, 1), (4, 1), (1, 1), (6, 1), (7, 2), (6, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (1, 1), (5, 1), (3, 2), (2, 1), (4, 1), (0, 1), (3, 1), (2, 1), (3, 2), (2, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (4, 1), (2, 1), (2, 1), (3, 2), (1, 1), (3, 1), (0, 1), (5, 1), (6, 2), (5, 1)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (3, 1), (1, 1), (7, 1), (5, 2), (4, 1), (6, 1), (2, 1), (5, 1), (0, 1), (1, 1), (2, 2)], #v[(11, 2), (10, 2), (5, 2), (9, 2), (4, 2), (2, 2), (8, 2), (6, 4), (5, 2), (7, 2), (3, 2), (6, 2), (1, 1), (0, 1), (1, 1)], #v[(10, 1), (9, 1), (4, 1), (8, 1), (3, 1), (1, 1), (7, 1), (5, 2), (4, 1), (6, 1), (2, 1), (5, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled528 : Vector Nat 15 := #v[0, 52, 204, 96, 194, 134, 132, 14, 12, 160, 160, 180, 24, 2, 24]
private def vertices528 : Vector code528.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code528.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code528.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code528.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code528.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code528.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code528.extra 0))⟩, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code528.extra 3))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code528.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code528.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code528.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code528.extra 4))⟩]
private def edges528 : List (code528.Vertex × code528.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code528.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code528.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code528.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code528.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code528.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code528.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code528.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code528.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code528.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code528.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code528.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code528.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code528.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code528.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code528.extra 3))⟩), (Sum.inr ⟨3, (⟨0, by decide⟩ : Fin (code528.extra 3))⟩, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code528.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code528.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code528.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code528.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code528.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code528.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw528 : bfsCheck 15 (adjData adj528) (witnessData witness528) = true :=
  Eq.refl true
private theorem scoresRaw528 : scoresCheck 15 4 (witnessData witness528) scaled528.toList = true :=
  Eq.refl true
private theorem marginRaw528 : marginCheck 15 (adjData adj528) scaled528.toList = true :=
  Eq.refl true
private theorem increasingRaw528 : increasing (vertices528.toList.map (vertexKey code528)) = true :=
  Eq.refl true
private theorem edgesRaw528 : ((orderedEdges code528) == edges528) = true :=
  Eq.refl true
private theorem adjRaw528 :
    ((predecessorsFrom code528 vertices528 edges528).toList == adj528.toList) = true :=
  Eq.refl true

private theorem adjChecked528 :
    (letI := codeOrder code528; indexedPredecessors code528.graph) = adj528 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code528 vertices528 increasingRaw528,
    beq_iff_eq.mp edgesRaw528]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw528)

private theorem strict528 :
    4 * codeD code528 < (Fintype.card code528.Vertex - 6) * codeC code528 :=
  MostafaFinal.strict_of_compact code528 adj528 witness528 scaled528 4
    adjChecked528.symm bfsRaw528 scoresRaw528 marginRaw528

private theorem decoded528 : decodeKey 4 [21, 288, 290, 561, 819] = some code528 := by
  have hserial : serialCode code528 = [21, 288, 290, 561, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code528 (by decide) (by decide +kernel)

private def code529 : Code 4 5 := ⟨#v[0, 1, 1, 2, 3].get, #v[1, 2, 2, 3, 3].get, #v[5, 0, 3, 0, 3].get⟩
private def adj529 : Vector (List (Fin 15)) 15 := #v[[1], [0, 3], [4, 7, 11], [1, 6], [2, 5, 9], [4, 12, 14], [3, 10], [2, 8], [7, 9], [4, 8], [6, 11], [2, 10], [5, 13], [12, 14], [5, 13]]
private def witness529 : Vector (Vector (Nat × Nat) 15) 15 :=
  #v[#v[(0, 1), (1, 1), (6, 1), (2, 1), (7, 1), (8, 1), (3, 1), (7, 1), (8, 1), (8, 1), (4, 1), (5, 1), (9, 1), (10, 2), (9, 1)], #v[(1, 1), (0, 1), (5, 1), (1, 1), (6, 1), (7, 1), (2, 1), (6, 1), (7, 1), (7, 1), (3, 1), (4, 1), (8, 1), (9, 2), (8, 1)], #v[(6, 1), (5, 1), (0, 1), (4, 1), (1, 1), (2, 1), (3, 1), (1, 1), (2, 1), (2, 1), (2, 1), (1, 1), (3, 1), (4, 2), (3, 1)], #v[(2, 1), (1, 1), (4, 1), (0, 1), (5, 1), (6, 1), (1, 1), (5, 1), (6, 1), (6, 1), (2, 1), (3, 1), (7, 1), (8, 2), (7, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (0, 1), (1, 1), (4, 1), (2, 1), (2, 1), (1, 1), (3, 1), (2, 1), (2, 1), (3, 2), (2, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (0, 1), (5, 1), (3, 1), (3, 1), (2, 1), (4, 1), (3, 1), (1, 1), (2, 2), (1, 1)], #v[(3, 1), (2, 1), (3, 1), (1, 1), (4, 1), (5, 1), (0, 1), (4, 1), (5, 1), (5, 1), (1, 1), (2, 1), (6, 1), (7, 2), (6, 1)], #v[(7, 1), (6, 1), (1, 1), (5, 1), (2, 1), (3, 1), (4, 1), (0, 1), (1, 1), (2, 1), (3, 1), (2, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (2, 1), (3, 1), (5, 1), (1, 1), (0, 1), (1, 1), (4, 1), (3, 1), (4, 1), (5, 2), (4, 1)], #v[(8, 1), (7, 1), (2, 1), (6, 1), (1, 1), (2, 1), (5, 1), (2, 1), (1, 1), (0, 1), (4, 1), (3, 1), (3, 1), (4, 2), (3, 1)], #v[(4, 1), (3, 1), (2, 1), (2, 1), (3, 1), (4, 1), (1, 1), (3, 1), (4, 1), (4, 1), (0, 1), (1, 1), (5, 1), (6, 2), (5, 1)], #v[(5, 1), (4, 1), (1, 1), (3, 1), (2, 1), (3, 1), (2, 1), (2, 1), (3, 1), (3, 1), (1, 1), (0, 1), (4, 1), (5, 2), (4, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (4, 1), (4, 1), (3, 1), (5, 1), (4, 1), (0, 1), (1, 1), (2, 2)], #v[(10, 2), (9, 2), (4, 2), (8, 2), (3, 2), (2, 2), (7, 2), (5, 2), (5, 2), (4, 2), (6, 2), (5, 2), (1, 1), (0, 1), (1, 1)], #v[(9, 1), (8, 1), (3, 1), (7, 1), (2, 1), (1, 1), (6, 1), (4, 1), (4, 1), (3, 1), (5, 1), (4, 1), (2, 2), (1, 1), (0, 1)]]
private def scaled529 : Vector Nat 15 := #v[0, 26, 106, 48, 94, 67, 66, 14, 2, 10, 80, 90, 12, 1, 12]
private def vertices529 : Vector code529.Vertex 15 := #v[Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code529.extra 0))⟩, Sum.inl 1, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code529.extra 0))⟩, Sum.inl 2, Sum.inl 3, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code529.extra 0))⟩, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code529.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code529.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code529.extra 2))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code529.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code529.extra 0))⟩, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code529.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code529.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code529.extra 4))⟩]
private def edges529 : List (code529.Vertex × code529.Vertex) := [(Sum.inl 0, Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code529.extra 0))⟩), (Sum.inr ⟨0, (⟨0, by decide⟩ : Fin (code529.extra 0))⟩, Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code529.extra 0))⟩), (Sum.inr ⟨0, (⟨1, by decide⟩ : Fin (code529.extra 0))⟩, Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code529.extra 0))⟩), (Sum.inr ⟨0, (⟨2, by decide⟩ : Fin (code529.extra 0))⟩, Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code529.extra 0))⟩), (Sum.inr ⟨0, (⟨3, by decide⟩ : Fin (code529.extra 0))⟩, Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code529.extra 0))⟩), (Sum.inr ⟨0, (⟨4, by decide⟩ : Fin (code529.extra 0))⟩, Sum.inl 1), (Sum.inl 1, Sum.inl 2), (Sum.inl 1, Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code529.extra 2))⟩), (Sum.inr ⟨2, (⟨0, by decide⟩ : Fin (code529.extra 2))⟩, Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code529.extra 2))⟩), (Sum.inr ⟨2, (⟨1, by decide⟩ : Fin (code529.extra 2))⟩, Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code529.extra 2))⟩), (Sum.inr ⟨2, (⟨2, by decide⟩ : Fin (code529.extra 2))⟩, Sum.inl 2), (Sum.inl 2, Sum.inl 3), (Sum.inl 3, Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code529.extra 4))⟩), (Sum.inr ⟨4, (⟨0, by decide⟩ : Fin (code529.extra 4))⟩, Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code529.extra 4))⟩), (Sum.inr ⟨4, (⟨1, by decide⟩ : Fin (code529.extra 4))⟩, Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code529.extra 4))⟩), (Sum.inr ⟨4, (⟨2, by decide⟩ : Fin (code529.extra 4))⟩, Sum.inl 3)]

private theorem bfsRaw529 : bfsCheck 15 (adjData adj529) (witnessData witness529) = true :=
  Eq.refl true
private theorem scoresRaw529 : scoresCheck 15 2 (witnessData witness529) scaled529.toList = true :=
  Eq.refl true
private theorem marginRaw529 : marginCheck 15 (adjData adj529) scaled529.toList = true :=
  Eq.refl true
private theorem increasingRaw529 : increasing (vertices529.toList.map (vertexKey code529)) = true :=
  Eq.refl true
private theorem edgesRaw529 : ((orderedEdges code529) == edges529) = true :=
  Eq.refl true
private theorem adjRaw529 :
    ((predecessorsFrom code529 vertices529 edges529).toList == adj529.toList) = true :=
  Eq.refl true

private theorem adjChecked529 :
    (letI := codeOrder code529; indexedPredecessors code529.graph) = adj529 := by
  rw [← predecessorsFrom_eq, vertexVector_of_increasing code529 vertices529 increasingRaw529,
    beq_iff_eq.mp edgesRaw529]
  exact Vector.toList_inj.mp (beq_iff_eq.mp adjRaw529)

private theorem strict529 :
    4 * codeD code529 < (Fintype.card code529.Vertex - 6) * codeC code529 :=
  MostafaFinal.strict_of_compact code529 adj529 witness529 scaled529 2
    adjChecked529.symm bfsRaw529 scoresRaw529 marginRaw529

private theorem decoded529 : decodeKey 4 [21, 288, 291, 560, 819] = some code529 := by
  have hserial : serialCode code529 = [21, 288, 291, 560, 819] := by decide +kernel
  rw [← hserial]
  exact decodeKey_serial code529 (by decide) (by decide +kernel)

def keys : List (List Nat) := [
  [20, 289, 291, 560, 819],
  [20, 290, 290, 560, 819],
  [21, 288, 290, 560, 820],
  [21, 288, 290, 561, 819],
  [21, 288, 291, 560, 819]
]

theorem all_strict : MostafaFinal.ScoresOn 4 keys := by
  have decoded : keys.filterMap (decodeKey 4) = [code525, code526, code527, code528, code529] := by
    simp only [keys, List.filterMap_cons, List.filterMap_nil, decoded525, decoded526, decoded527, decoded528, decoded529]
  intro c hc _
  rw [decoded] at hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl
  · exact strict525
  · exact strict526
  · exact strict527
  · exact strict528
  · exact strict529

end ScoreK4From0525To0530
